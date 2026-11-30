import New.Congruences.BrumerStark.HilbertFullAdelicGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Exponential decay of the actual Hilbert cusp vector

At each finite frame the Fourier frequencies belong to a fractional ideal.
The quotient of a nonzero principal frequency ideal by the support ideal is
integral. Its norm bounds the Fourier exponent below in terms of the product
of the imaginary coordinates. Absolute convergence at a fixed interior point
then bounds the whole series uniformly over the real parts.
-/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField FractionalIdeal Matrix
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "d" => Fintype.card V

private theorem support_norm_le {J : FIˣ} {ξ : F} (hm : ξ ∈ J.val)
    (hp : ∀ v, 0 < realEmb F v ξ) : (absNorm J.val : ℝ) ≤ ∏ v, realEmb F v ξ := by
  have hξ : ξ ≠ 0 := fun he ↦ by simpa [he] using hp (Classical.ofNonempty : V)
  let P := spanSingleton (𝓞 F)⁰ ξ
  have hP : P ≠ 0 := spanSingleton_ne_zero_iff.mpr hξ
  obtain ⟨I, hI⟩ := le_one_iff_exists_coeIdeal.mp
    ((mul_le_mul_left (spanSingleton_le_iff_mem.mpr hm) J.val⁻¹).trans_eq (mul_inv_cancel₀ J.ne_zero))
  have hn : I ≠ ⊥ := coeIdeal_ne_zero.mp (hI.symm ▸ mul_ne_zero hP (inv_ne_zero J.ne_zero))
  have h : ((I : FI) * J.val) = P := by rw [hI, mul_assoc, inv_mul_cancel₀ J.ne_zero, mul_one]
  have he := congrArg absNorm h
  rw [map_mul, coeIdeal_absNorm, absNorm_span_singleton] at he
  have h1 : (1 : ℚ) ≤ I.absNorm := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hn)
  rw [prod_realEmb_eq_abs_norm F hp, ← he]
  exact_mod_cast (le_mul_of_one_le_left (absNorm_nonneg J.val) h1)

private theorem weighted_trace_lower {J : FIˣ} {ξ : F} (hm : ξ ∈ J.val)
    (hp : ∀ v, 0 < realEmb F v ξ) (y : V → ℝ) (hy : ∀ v, 0 ≤ y v) :
    ((absNorm J.val : ℝ) * ∏ v, y v) ^ ((d : ℝ)⁻¹) ≤ ∑ v, realEmb F v ξ * y v := by
  let t (v : V) := realEmb F v ξ * y v
  have ht (v : V) : 0 ≤ t v := mul_nonneg (hp v).le (hy v)
  have hJ : 0 ≤ (absNorm J.val : ℝ) := by exact_mod_cast absNorm_nonneg J.val
  have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset V)) (f := t)
    (g := fun _ ↦ ∑ v, t v) (fun v _ ↦ ht v)
    (fun v hv ↦ Finset.single_le_sum (fun i _ ↦ ht i) hv)
  rw [Finset.prod_const, Finset.card_univ] at hprod
  apply (Real.rpow_inv_le_iff_of_pos (mul_nonneg hJ (Finset.prod_nonneg fun v _ ↦ hy v))
    (Finset.sum_nonneg fun v _ ↦ ht v) (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [Real.rpow_natCast]
  apply le_trans _ hprod
  simpa only [t, Finset.prod_mul_distrib] using
    mul_le_mul_of_nonneg_right (support_norm_le hm hp) (Finset.prod_nonneg fun v _ ↦ hy v)

omit [IsTotallyReal F] in
private theorem expTr_norm (ξ : F) (z : V → ℂ) :
    ‖expTr (realEmb F) ξ z‖ = Real.exp (-(2 * Real.pi) * ∑ v, realEmb F v ξ * (z v).im) := by
  simp [expTr, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem expansion_decay {f : (V → ℂ) → ℂ} {b : F → ℂ} {J : FIˣ}
    (hf : HasExpansion (realEmb F) f b)
    (hs : ∀ ξ, b ξ ≠ 0 → ξ ∈ J.val ∧ ∀ v, 0 < realEmb F v ξ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ z : V → ℂ, (∀ v, 2 ≤ (z v).im) →
      ‖f z‖ ≤ C * Real.exp (-c * (∏ v, (z v).im) ^ ((d : ℝ)⁻¹)) := by
  let z₀ : V → ℂ := fun _ ↦ Complex.I
  let m (ξ : F) := ‖b ξ * expTr (realEmb F) ξ z₀‖
  have hm : Summable m := (hf z₀ (fun _ ↦ by simp [z₀])).summable.norm
  let B := (absNorm J.val : ℝ)
  have hB : 0 < B := by
    dsimp [B]
    exact_mod_cast lt_of_le_of_ne (absNorm_nonneg J.val) (Ne.symm (absNorm_eq_zero_iff.not.mpr J.ne_zero))
  let r := (d : ℝ)⁻¹
  refine ⟨∑' ξ, m ξ, Real.pi * B ^ r, tsum_nonneg (fun _ ↦ norm_nonneg _),
    mul_pos Real.pi_pos (Real.rpow_pos_of_pos hB r), fun z hz ↦ ?_⟩
  let y (v : V) := (z v).im
  have hy (v : V) : 0 ≤ y v := le_trans (by norm_num : (0:ℝ) ≤ 2) (hz v)
  let E := Real.exp (-(Real.pi * B ^ r) * (∏ v, y v) ^ r)
  have bound (ξ : F) : ‖b ξ * expTr (realEmb F) ξ z‖ ≤ m ξ * E := by
    by_cases h : b ξ = 0
    · simp [h, m]
    obtain ⟨hJ, hp⟩ := hs ξ h
    have htr := weighted_trace_lower hJ hp y hy
    rw [Real.mul_rpow hB.le (Finset.prod_nonneg fun v _ ↦ hy v)] at htr
    have hdiff : (∑ v, realEmb F v ξ) * 2 ≤ ∑ v, realEmb F v ξ * y v := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hz v) (hp v).le
    simp only [m, norm_mul, expTr_norm, z₀, Complex.I_im, mul_one, E, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    change -(2 * Real.pi) * (∑ v, realEmb F v ξ * y v) ≤ _
    dsimp only [r, B] at *
    nlinarith only [mul_le_mul_of_nonneg_left htr Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hdiff Real.pi_pos.le]
  have hz' := hf z (fun v ↦ lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (hz v))
  rw [← hz'.tsum_eq, ← Summable.tsum_mul_right E hm]
  exact (norm_tsum_le_tsum_norm hz'.summable.norm).trans
    (hz'.summable.norm.tsum_le_tsum bound (hm.mul_right E))

variable {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}

/-- Uniform cusp decay at any finite frame of the stabilized eigenform, including
frames at ramified level. The exponent is expressed in the geometric mean height. -/
theorem hilbertOrdinaryAdelicForm_decay (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (g : GL (Fin 2) (𝔸f F)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ z : V → ℂ, (∀ v, 2 ≤ (z v).im) →
      ‖hilbertOrdinaryAdelicForm H hN g z‖ ≤ C * Real.exp (-c * (∏ v, (z v).im) ^ ((d : ℝ)⁻¹)) := by
  obtain ⟨J,b,hb,hs⟩ := (hilbertOrdinaryAdelicForm_all_frames H hN g).2
  exact expansion_decay hb hs

end ERH.DKRibet
