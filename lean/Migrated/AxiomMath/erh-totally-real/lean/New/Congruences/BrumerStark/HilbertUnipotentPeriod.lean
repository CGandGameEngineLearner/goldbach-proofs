import New.Congruences.BrumerStark.HilbertLocalizedAdelic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A vanishing unipotent period on the actual Hilbert cusp form

At every finite frame, the dual of the Fourier lattice contains a positive
rational integer. Translation by the corresponding real line parameter gives
a nontrivial integral frequency for every nonzero term, since all its real
embeddings are positive. Absolute convergence on a single horizontal line
justifies integration of the entire expansion.
-/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField MeasureTheory
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F

private theorem trace_period (J : FIˣ) :
    ∃ m : ℕ, 0 < m ∧ ∀ ξ ∈ J.val, ∃ j : ℤ, embTrace (realEmb F) ξ * m = j := by
  let D := FractionalIdeal.dual ℤ ℚ J.val
  have hD : D ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ J.ne_zero
  let m := D.num.absNorm
  have hm : 0 < m := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
    (FractionalIdeal.num_eq_zero_iff.not.mpr hD))
  have hmem : (m : F) ∈ D := D.num_le ((IsLocalization.mem_coeSubmodule _ _).mpr
    ⟨_, D.num.absNorm_mem, by simp [m]⟩)
  refine ⟨m,hm,fun ξ hξ ↦ ?_⟩
  obtain ⟨j,hj⟩ := (FractionalIdeal.mem_dual J.ne_zero).mp hmem ξ hξ
  refine ⟨j,?_⟩
  rw [Algebra.traceForm_apply, show (m : F) * ξ = (m : ℚ) • ξ by simp [Algebra.smul_def],map_smul] at hj
  rw [embTrace_realEmb]
  have h := congrArg (fun x : ℚ ↦ (x : ℝ)) hj
  simpa [smul_eq_mul,mul_comm] using h.symm

omit [IsTotallyReal F] in
private theorem horizontal_exp (ξ : F) (m : ℕ) (t : ℝ) (z : V → ℂ) :
    expTr (realEmb F) ξ (fun v ↦ z v + (t : ℂ) * m) =
      expTr (realEmb F) ξ z * Complex.exp
        ((((embTrace (realEmb F) ξ * m : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) * t) := by
  rw [show (fun v ↦ z v + (t : ℂ) * m) = z + fun _ ↦ (t : ℂ) * m from rfl,expTr_add_point]
  apply congrArg (fun u : ℂ ↦ expTr (realEmb F) ξ z * u)
  unfold expTr
  apply congrArg Complex.exp
  unfold embTrace
  rw [← Finset.sum_mul,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  ring

private theorem positive_expansion_period {f : (V → ℂ) → ℂ} {b : F → ℂ} {J : FIˣ}
    (hb : HasExpansion (realEmb F) f b)
    (hs : ∀ ξ, b ξ ≠ 0 → ξ ∈ J.val ∧ ∀ v, 0 < realEmb F v ξ) :
    ∃ m : ℕ, 0 < m ∧ ∀ z ∈ hilbertTube V,
      (∫ t in (0 : ℝ)..1, f (fun v ↦ z v + (t : ℂ) * m)) = 0 := by
  obtain ⟨m,hm,hj⟩ := trace_period J
  refine ⟨m,hm,fun z hz ↦ ?_⟩
  let c (ξ : F) := b ξ * expTr (realEmb F) ξ z
  let freq (ξ : F) := embTrace (realEmb F) ξ * m
  let term (ξ : F) (t : ℝ) := c ξ * Complex.exp (((freq ξ : ℂ) * (2 * Real.pi * Complex.I)) * t)
  have hsum (t : ℝ) : HasSum (fun ξ ↦ term ξ t) (f (fun v ↦ z v + (t : ℂ) * m)) := by
    have hy : (fun v ↦ z v + (t : ℂ) * m) ∈ hilbertTube V := fun v ↦ by simpa using hz v
    exact (hb _ hy).congr_fun fun ξ ↦ by simp only [horizontal_exp,c,term,freq,mul_assoc]
  have hnorm (ξ : F) (t : ℝ) : ‖term ξ t‖ = ‖c ξ‖ := by
    simp [term,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hmeas (ξ : F) : Continuous (term ξ) := by unfold term; fun_prop
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ : μ Set.univ = 1 := by simp [μ,Real.volume_Ioc]
  have hbound : (∑' ξ, ∫⁻ t, ‖term ξ t‖ₑ ∂μ) ≠ ⊤ := by
    have he (ξ : F) (t : ℝ) : ‖term ξ t‖ₑ = ‖c ξ‖ₑ := by simp [← ofReal_norm,hnorm]
    simpa only [he,lintegral_const,hμ,mul_one] using
      (tsum_eNorm_ne_top_iff_summable_norm.mpr (hb z hz).summable.norm)
  have havg (ξ : F) : (∫ t, term ξ t ∂μ) = 0 := by
    change (∫ t in Set.Ioc 0 1, term ξ t) = 0
    rw [← intervalIntegral.integral_of_le zero_le_one]
    by_cases h : b ξ = 0
    · simp [term,c,h]
    obtain ⟨hJ,hpos⟩ := hs ξ h
    obtain ⟨j,he⟩ := hj ξ hJ
    have hjpos : 0 < (j : ℝ) := he ▸ mul_pos (Finset.sum_pos (fun v _ ↦ hpos v) Finset.univ_nonempty) (Nat.cast_pos.mpr hm)
    have hn : (j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by exact_mod_cast hjpos.ne')
    simp only [term, freq,he,Complex.ofReal_intCast,intervalIntegral.integral_const_mul]
    rw [integral_exp_mul_complex (mul_ne_zero hn (by exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))]
    simp [Complex.exp_int_mul_two_pi_mul_I]
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ t, f _ ∂μ) = 0
  simp_rw [← fun t ↦ (hsum t).tsum_eq]
  rw [integral_tsum (fun ξ ↦ (hmeas ξ).aestronglyMeasurable) hbound]
  simp [havg]

/-- One positive integer period at each finite frame kills the entire ordinary
cusp form on every horizontal line in the Hilbert tube. -/
theorem hilbertOrdinaryAdelicForm_unipotent_period
    {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ} {N : Ideal (𝓞 F)}
    {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
    (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) (g : GL (Fin 2) (𝔸f F)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z ∈ hilbertTube V,
      (∫ t in (0 : ℝ)..1, hilbertOrdinaryAdelicForm H hN g (fun v ↦ z v + (t : ℂ) * m)) = 0 := by
  obtain ⟨J,b,hb,hs⟩ := (hilbertOrdinaryAdelicForm_all_frames H hN g).2
  exact positive_expansion_period hb hs

end ERH.DKRibet
