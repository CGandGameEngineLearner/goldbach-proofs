import DedekindZetaZeroFree.LFunctions.Hecke.FunctionalEquation.Principal
import Lib.Analytic.HeckeHalfPlane
import Lib.General.Algebra.FittingIdealTensor
import New.Congruences.FirstOrder.CassouNoguesDescent
import New.Congruences.FirstOrder.FittingRelationsOf
import New.Congruences.FirstOrder.ShintaniCongruence
import New.Congruences.FirstOrder.TrianglePrimes

/-!
# M2 Odd classes over totally real fields: Reduction 1 (`DeligneRibet` at `b = 0`) and sharp `Y_e`

This file implements M2 Reduction 1 (`grh/ERH-RESEARCH.md` `## M2`, `carbon-16` / `carbon-26`) on
top of `New.Congruences.FirstOrder.TrianglePrimes` with zero `Lib.Tate` dependencies:

* `New.IsDirichletValue`: analytic continuation value of a Dirichlet series over ideals of a number
  field `F`, with uniqueness, linearity, and finite Euler-factor removal (`remove_primes`).
* `New.OddPart.IsRelSymbol`, `New.OddPart.relChar`, `New.OddPart.classCoeff`: the quadratic symbol
  `ε` of `E / E⁺` (and its `ℓ`-depleted version `η`), its `(e + 1)`-st power `relChar ε e`, and the
  class indicator `classCoeff ℓ η b p` on `(ℤ/ℓ^b)ˣ × {±1}`.
* `New.OddPart.DeligneRibetStatement`: the congruence of Deligne–Ribet (1980, Theorem (0.4)) for
  the cyclotomic layers `E(μ_{ℓ^b}) / E⁺`.
* **Reduction 1 (`New.OddPart.exists_natCast_mul_smoothed_eq_intCast`,
  `New.OddPart.padicValRat_smoothed_relValue_nonneg`, `New.OddPart.natCast_oddClassInt`):** at
  `b = 0`, `(p.1 : ZMod 1).val = 0`, so for every `e ≥ 1`, `0 ^ e = 0` kills the entire `z₀` term
  in `DeligneRibetStatement ℓ E 0 e 0`. Consequently, `ℓ`-integrality of the smoothed `L`-value
  `(1 - ε(𝔮)^(e+1) N𝔮^(e+1)) · R_e · L(-e, ε^(e+1))` follows from `DeligneRibetStatement ℓ E 0 e 0`
  **alone** — eliminating `BrumerStarkStatement` at ALL odd primes `ℓ` AND eliminating the residue-
  characteristic constraint `r > [E⁺ : ℚ] + 1` (and hence `(d + 1)!`) on the two auxiliary primes
  `𝔮₁, 𝔮₂`.
* `New.OddPart.exists_aux_primes_le`: two unramified primes `𝔮₁, 𝔮₂` of `E⁺` over distinct rational
  primes `p₁ ≠ p₂` not dividing `|disc E|` with `𝔮ᵢ.q ≤ (|disc E| + 1) ^ (2 * [E⁺ : ℚ])` (no
  `(d + 1)!` factor!).
* `New.OddPart.oddClassInt`, `New.OddPart.oddClassInt_le`, `New.OddPart.log_oddClassInt_le`: the
  integer `Y_e = |(N𝔮₁^(2(e+1)) - 1) (N𝔮₂^(2(e+1)) - 1) · R_e · L|` and its sharpened polynomial
  bound `log Y_e ≤ C · ([E : ℚ] + e + log |disc E| + 2) ^ 3`.
-/

noncomputable section

open NumberField Finset

/-! ## Values of the analytic continuation of an ideal Dirichlet series -/

namespace New

variable {F : Type*} [Field F] [NumberField F]

/-- `z` is the value at `k` of the analytic continuation to `ℂ \ {1}` of the Dirichlet series
`∑ c I · N(I) ^ (-s)` over the ideals `I` of `𝓞 F`. -/
def IsDirichletValue (c : Ideal (𝓞 F) → ℂ) (k z : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {1}ᶜ ∧
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun I : Ideal (𝓞 F) ↦ c I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧
    f k = z

namespace IsDirichletValue

variable {c c' : Ideal (𝓞 F) → ℂ} {k z z' : ℂ}

/-- For `k ≠ 1`, the analytic continuation value is unique (identity theorem on `ℂ \ {1}`). -/
theorem unique (hk : k ≠ 1) (h : IsDirichletValue c k z) (h' : IsDirichletValue c k z') :
    z = z' := by
  obtain ⟨f, hf, hsum, rfl⟩ := h
  obtain ⟨f', hf', hsum', rfl⟩ := h'
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) 1).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : f =ᶠ[nhds (2 : ℂ)] f' := by
    filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s hs
    exact (hsum s hs).unique (hsum' s hs)
  exact (hf.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hf'.analyticOnNhd isOpen_compl_singleton) hconn h2 hev (by simpa using hk)

/-- The zero series has value `0`. -/
theorem zero (k : ℂ) : IsDirichletValue (fun _ : Ideal (𝓞 F) ↦ (0 : ℂ)) k 0 :=
  ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ by simp, rfl⟩

/-- Changing the coefficient at `⊥` (whose norm is `0`) does not change the value. -/
theorem congr (h : IsDirichletValue c k z) (hc : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → c I = c' I) :
    IsDirichletValue c' k z := by
  obtain ⟨f, hf, hsum, rfl⟩ := h
  refine ⟨f, hf, fun s hs ↦ ?_, rfl⟩
  have hs0 : -s ≠ 0 := by
    intro h0
    have hre : s.re = 0 := by simpa using congrArg Complex.re (neg_eq_zero.mp h0)
    linarith
  refine (hsum s hs).congr_fun fun I ↦ ?_
  by_cases hI : I = ⊥
  · subst hI
    simp [Ideal.absNorm_bot, Complex.zero_cpow hs0]
  · rw [hc I hI]

/-- Scaling the coefficients by a constant scales the value. -/
theorem const_mul (a : ℂ) (h : IsDirichletValue c k z) :
    IsDirichletValue (fun I ↦ a * c I) k (a * z) := by
  obtain ⟨f, hf, hsum, rfl⟩ := h
  refine ⟨fun s ↦ a * f s, (differentiableOn_const a).mul hf, fun s hs ↦ ?_, rfl⟩
  simpa [mul_assoc] using (hsum s hs).mul_left a

/-- Adding two coefficient functions adds their values. -/
theorem add (h : IsDirichletValue c k z) (h' : IsDirichletValue c' k z') :
    IsDirichletValue (fun I ↦ c I + c' I) k (z + z') := by
  obtain ⟨f, hf, hsum, rfl⟩ := h
  obtain ⟨f', hf', hsum', rfl⟩ := h'
  refine ⟨fun s ↦ f s + f' s, hf.add hf', fun s hs ↦ ?_, rfl⟩
  simpa [add_mul] using (hsum s hs).add (hsum' s hs)

/-- Finite sums of Dirichlet series add their values. -/
theorem sum {ι : Type*} (S : Finset ι) {c : ι → Ideal (𝓞 F) → ℂ} {z : ι → ℂ}
    (h : ∀ i ∈ S, IsDirichletValue (c i) k (z i)) :
    IsDirichletValue (fun I ↦ ∑ i ∈ S, c i I) k (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsDirichletValue.zero k
  | insert a S ha ih =>
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

open Classical in
/-- Removing the Euler factor at a single nonzero prime ideal `P` multiplies the value at `k` by
`1 - c P · N(P) ^ (-k)`, whenever `c (P * J) = c P * c J`. -/
theorem remove_prime {P : Ideal (𝓞 F)} (hP : P ≠ ⊥)
    (hmul : ∀ J : Ideal (𝓞 F), c (P * J) = c P * c J) (h : IsDirichletValue c k z) :
    IsDirichletValue (fun I ↦ if P ∣ I then 0 else c I) k
      ((1 - c P * (Ideal.absNorm P : ℂ) ^ (-k)) * z) := by
  obtain ⟨f, hf, hsum, rfl⟩ := h
  have hP_pos : (0 : ℝ) < Ideal.absNorm P :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hP))
  have hP_ne : (Ideal.absNorm P : ℂ) ≠ 0 := by exact_mod_cast hP_pos.ne'
  let g (s : ℂ) : ℂ := (1 - c P * (Ideal.absNorm P : ℂ) ^ (-s)) * f s
  have hg_diff : DifferentiableOn ℂ g {1}ᶜ := by
    have hpow : Differentiable ℂ (fun s : ℂ ↦ (Ideal.absNorm P : ℂ) ^ (-s)) :=
      (differentiable_neg).const_cpow (Or.inl hP_ne)
    exact ((differentiableOn_const 1).sub ((differentiableOn_const (c P)).mul hpow.differentiableOn)).mul hf
  refine ⟨g, hg_diff, fun s hs ↦ ?_, rfl⟩
  have hs0 : -s ≠ 0 := by
    intro h0
    have hre : s.re = 0 := by simpa using congrArg Complex.re (neg_eq_zero.mp h0)
    linarith
  have h_shift : HasSum (fun I : Ideal (𝓞 F) ↦
      (if P ∣ I then c I else 0) * (Ideal.absNorm I : ℂ) ^ (-s))
      (c P * (Ideal.absNorm P : ℂ) ^ (-s) * f s) := by
    have h_inj : Function.Injective (fun J : Ideal (𝓞 F) ↦ P * J) :=
      mul_right_injective₀ hP
    have h_mul_sum : HasSum (fun J : Ideal (𝓞 F) ↦
        (c P * (Ideal.absNorm P : ℂ) ^ (-s)) * (c J * (Ideal.absNorm J : ℂ) ^ (-s)))
        (c P * (Ideal.absNorm P : ℂ) ^ (-s) * f s) :=
      (hsum s hs).mul_left _
    have h_eq_term (J : Ideal (𝓞 F)) :
        (if P ∣ P * J then c (P * J) else 0) * (Ideal.absNorm (P * J) : ℂ) ^ (-s) =
          (c P * (Ideal.absNorm P : ℂ) ^ (-s)) * (c J * (Ideal.absNorm J : ℂ) ^ (-s)) := by
      rw [ite_eq_left (dvd_mul_right P J), hmul J, map_mul, Nat.cast_mul]
      by_cases hJ : J = ⊥
      · subst hJ
        simp [Ideal.absNorm_bot, Complex.zero_cpow hs0]
      · have hJ_pos : (0 : ℝ) < Ideal.absNorm J :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hJ))
        rw [← Complex.ofReal_natCast (Ideal.absNorm P), ← Complex.ofReal_natCast (Ideal.absNorm J),
          Complex.mul_cpow_ofReal_nonneg hP_pos.le hJ_pos.le]
        ring
    have h_comp : HasSum ((fun I : Ideal (𝓞 F) ↦
        (if P ∣ I then c I else 0) * (Ideal.absNorm I : ℂ) ^ (-s)) ∘ (fun J ↦ P * J))
        (c P * (Ideal.absNorm P : ℂ) ^ (-s) * f s) :=
      h_mul_sum.congr_fun fun J ↦ by
        dsimp only [Function.comp_apply]
        exact h_eq_term J
    refine (Function.Injective.hasSum_iff h_inj ?_).1 h_comp
    intro I hI
    have h_ndvd : ¬P ∣ I := fun ⟨J, hJ⟩ ↦ hI ⟨J, hJ.symm⟩
    rw [ite_eq_right h_ndvd, zero_mul]
  have h_sub := (hsum s hs).sub h_shift
  have h_sub_eq : f s - c P * (Ideal.absNorm P : ℂ) ^ (-s) * f s = g s := by
    dsimp only [g]
    ring
  rw [h_sub_eq] at h_sub
  refine h_sub.congr_fun fun I ↦ ?_
  dsimp only
  by_cases hPI : P ∣ I
  · rw [ite_eq_left hPI, ite_eq_left hPI, sub_self, zero_mul]
  · rw [ite_eq_right hPI, ite_eq_right hPI, zero_mul, sub_zero]

open Classical in
/-- Removing the Euler factors at a finite set `T` of nonzero prime ideals multiplies the value at
`k` by `∏ P ∈ T, (1 - c P · N(P) ^ (-k))`. -/
theorem remove_primes (T : Finset (Ideal (𝓞 F))) (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥)
    (hmul : ∀ P ∈ T, ∀ J : Ideal (𝓞 F), c (P * J) = c P * c J) (h : IsDirichletValue c k z) :
    IsDirichletValue (fun I ↦ if ∃ P ∈ T, P ∣ I then 0 else c I) k
      ((∏ P ∈ T, (1 - c P * (Ideal.absNorm P : ℂ) ^ (-k))) * z) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | insert P S hPS ih =>
    have hP_prime : P.IsPrime := (hT P (Finset.mem_insert_self P S)).1
    have hP_ne : P ≠ ⊥ := (hT P (Finset.mem_insert_self P S)).2
    have hS := ih (fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ))
      (fun Q hQ ↦ hmul Q (Finset.mem_insert_of_mem hQ))
    let cS (I : Ideal (𝓞 F)) : ℂ := if ∃ Q ∈ S, Q ∣ I then 0 else c I
    have hP_cS : cS P = c P := by
      have h_no : ¬∃ Q ∈ S, Q ∣ P := by
        rintro ⟨Q, hQ, hQP⟩
        have hQ_prime : Q.IsPrime := (hT Q (Finset.mem_insert_of_mem hQ)).1
        have hQ_ne : Q ≠ ⊥ := (hT Q (Finset.mem_insert_of_mem hQ)).2
        have h_eq : P = Q := (hP_prime.isMaximal hP_ne).eq_of_le hQ_prime.ne_top
          (Ideal.dvd_iff_le.1 hQP)
        exact hPS (h_eq ▸ hQ)
      exact ite_eq_right h_no
    have hmul_cS (J : Ideal (𝓞 F)) : cS (P * J) = cS P * cS J := by
      rw [hP_cS]
      by_cases hJ : ∃ Q ∈ S, Q ∣ J
      · have hPJ : ∃ Q ∈ S, Q ∣ P * J := hJ.imp fun Q ⟨hQ, hd⟩ ↦ ⟨hQ, hd.mul_left P⟩
        simp only [cS, hJ, hPJ, ↓reduceIte, mul_zero]
      · have hPJ : ¬∃ Q ∈ S, Q ∣ P * J := by
          rintro ⟨Q, hQ, hd⟩
          have hQ_prime : Q.IsPrime := (hT Q (Finset.mem_insert_of_mem hQ)).1
          have hQ_ne : Q ≠ ⊥ := (hT Q (Finset.mem_insert_of_mem hQ)).2
          rcases hQ_prime.mul_le.1 (Ideal.dvd_iff_le.1 hd) with hQP | hQJ
          · have h_eq : P = Q := (hP_prime.isMaximal hP_ne).eq_of_le hQ_prime.ne_top hQP
            exact hPS (h_eq ▸ hQ)
          · exact hJ ⟨Q, hQ, Ideal.dvd_iff_le.2 hQJ⟩
        simp only [cS, hJ, hPJ, ↓reduceIte, hmul P (Finset.mem_insert_self P S) J]
    have h_step := hS.remove_prime hP_ne hmul_cS
    rw [hP_cS, ← mul_assoc,
      ← Finset.prod_insert (f := fun Q ↦ 1 - c Q * (Ideal.absNorm Q : ℂ) ^ (-k)) hPS] at h_step
    refine h_step.congr fun I _ ↦ ?_
    by_cases hPI : P ∣ I
    · have h1 : ∃ Q ∈ insert P S, Q ∣ I := ⟨P, Finset.mem_insert_self P S, hPI⟩
      simp only [hPI, h1, ↓reduceIte]
    · by_cases hSI : ∃ Q ∈ S, Q ∣ I
      · have h1 : ∃ Q ∈ insert P S, Q ∣ I :=
          hSI.imp fun Q ⟨hQ, hd⟩ ↦ ⟨Finset.mem_insert_of_mem hQ, hd⟩
        simp only [cS, hPI, hSI, h1, ↓reduceIte]
      · have h1 : ¬∃ Q ∈ insert P S, Q ∣ I := by
          rintro ⟨Q, hQ, hd⟩
          rcases Finset.mem_insert.1 hQ with rfl | hQS
          · exact hPI hd
          ·         exact hSI ⟨Q, hQS, hd⟩
        simp only [cS, hPI, hSI, h1, ↓reduceIte]

open Classical in
/-- The part of a Dirichlet series over the multiples of a nonzero ideal `P`: if
`c (P * J) = d J` for all `J`, the series of `I ↦ [P ∣ I] · c I` is `N(P)^(-s)` times the series
of `d` (Team E `erh-11`, `DeligneRibetSmoothed`). -/
theorem shift {F : Type*} [Field F] [NumberField F] {c d : Ideal (𝓞 F) → ℂ} {k z : ℂ}
    {P : Ideal (𝓞 F)} (hP : P ≠ ⊥) (hcd : ∀ J : Ideal (𝓞 F), c (P * J) = d J)
    (h : IsDirichletValue d k z) :
    IsDirichletValue (fun I ↦ if P ∣ I then c I else 0) k ((Ideal.absNorm P : ℂ) ^ (-k) * z) := by
  obtain ⟨f, hf, hsum, rfl⟩ := h
  have hP_pos : (0 : ℝ) < Ideal.absNorm P :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hP))
  have hP_ne : (Ideal.absNorm P : ℂ) ≠ 0 := by exact_mod_cast hP_pos.ne'
  have hpow : Differentiable ℂ (fun s : ℂ ↦ (Ideal.absNorm P : ℂ) ^ (-s)) :=
    (differentiable_neg).const_cpow (Or.inl hP_ne)
  refine ⟨fun s ↦ (Ideal.absNorm P : ℂ) ^ (-s) * f s, hpow.differentiableOn.mul hf,
    fun s hs ↦ ?_, rfl⟩
  have hs0 : -s ≠ 0 := by
    intro h0
    have hre : s.re = 0 := by simpa using congrArg Complex.re (neg_eq_zero.mp h0)
    linarith
  have h_inj : Function.Injective (fun J : Ideal (𝓞 F) ↦ P * J) := mul_right_injective₀ hP
  have h_mul_sum : HasSum (fun J : Ideal (𝓞 F) ↦
      (Ideal.absNorm P : ℂ) ^ (-s) * (d J * (Ideal.absNorm J : ℂ) ^ (-s)))
      ((Ideal.absNorm P : ℂ) ^ (-s) * f s) := (hsum s hs).mul_left _
  have h_eq_term (J : Ideal (𝓞 F)) :
      (if P ∣ P * J then c (P * J) else 0) * (Ideal.absNorm (P * J) : ℂ) ^ (-s) =
        (Ideal.absNorm P : ℂ) ^ (-s) * (d J * (Ideal.absNorm J : ℂ) ^ (-s)) := by
    rw [ite_eq_left (dvd_mul_right P J), hcd J, map_mul, Nat.cast_mul]
    by_cases hJ : J = ⊥
    · subst hJ
      simp [Ideal.absNorm_bot, Complex.zero_cpow hs0]
    · have hJ_pos : (0 : ℝ) < Ideal.absNorm J :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hJ))
      rw [← Complex.ofReal_natCast (Ideal.absNorm P), ← Complex.ofReal_natCast (Ideal.absNorm J),
        Complex.mul_cpow_ofReal_nonneg hP_pos.le hJ_pos.le]
      ring
  have h_comp : HasSum ((fun I : Ideal (𝓞 F) ↦
      (if P ∣ I then c I else 0) * (Ideal.absNorm I : ℂ) ^ (-s)) ∘ (fun J ↦ P * J))
      ((Ideal.absNorm P : ℂ) ^ (-s) * f s) :=
    h_mul_sum.congr_fun fun J ↦ by
      dsimp only [Function.comp_apply]
      exact h_eq_term J
  refine (Function.Injective.hasSum_iff h_inj ?_).1 h_comp
  intro I hI
  have h_ndvd : ¬P ∣ I := fun ⟨J, hJ⟩ ↦ hI ⟨J, hJ.symm⟩
  dsimp only
  rw [ite_eq_right h_ndvd, zero_mul]

end IsDirichletValue

end New

/-! ## Quadratic symbol of `E / E⁺`, Deligne–Ribet congruence, and M2 Reduction 1 -/

namespace New.OddPart

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- `IsRelSymbol ℓ E η` says `η : Ideal (𝓞 E⁺) →* ℤ` is the quadratic symbol of `E / E⁺` with the
primes above `ℓ` removed: `0` at primes dividing `ℓ` or ramifying in `E`, `+1` at unramified split
primes, and `-1` at unramified inert primes. When `ℓ = 1`, no prime divides `1`, giving the full
quadratic symbol `ε` of `E / E⁺`. -/
structure IsRelSymbol (ℓ : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ) : Prop where
  apply_of_dvd : ∀ v : FinPlace (maximalRealSubfield E),
    (ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal → η v.asIdeal = 0
  apply_of_split : ∀ w : FinPlace E,
    (ℓ : 𝓞 (maximalRealSubfield E)) ∉ (w.below (maximalRealSubfield E)).asIdeal → star w ≠ w →
      η (w.below (maximalRealSubfield E)).asIdeal = 1
  apply_of_ramified : ∀ w : FinPlace E, star w = w → w.q = (w.below (maximalRealSubfield E)).q →
    η (w.below (maximalRealSubfield E)).asIdeal = 0
  apply_of_inert : ∀ w : FinPlace E,
    (ℓ : 𝓞 (maximalRealSubfield E)) ∉ (w.below (maximalRealSubfield E)).asIdeal → star w = w →
      w.q ≠ (w.below (maximalRealSubfield E)).q →
      η (w.below (maximalRealSubfield E)).asIdeal = -1

/-- The primitive character `relChar ε e`: `ε` when `e` is even, and the trivial character `1` when
`e` is odd (matching `ε ^ (e + 1)` away from ramified primes). -/
def relChar (ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ) (e : ℕ)
    (I : Ideal (𝓞 (maximalRealSubfield E))) : ℤ :=
  if Even e then ε I else 1

omit [NumberField E] [IsCMField E] in
lemma relChar_mul (ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ) (e : ℕ)
    (I J : Ideal (𝓞 (maximalRealSubfield E))) :
    relChar ε e (I * J) = relChar ε e I * relChar ε e J := by
  unfold relChar
  split_ifs <;> simp

omit [NumberField E] [IsCMField E] in
lemma natCast_one_notMem (v : FinPlace (maximalRealSubfield E)) :
    ((1 : ℕ) : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal := by
  rw [Nat.cast_one]
  exact fun h ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

lemma IsRelSymbol.apply_eq_of_notMem {ℓ : ℕ} {η ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol ℓ E η) (hε : IsRelSymbol 1 E ε) (v : FinPlace (maximalRealSubfield E))
    (hv : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal) : η v.asIdeal = ε v.asIdeal := by
  obtain ⟨w, rfl⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield E) E) v
  by_cases h_split : star w ≠ w
  · rw [hη.apply_of_split w hv h_split, hε.apply_of_split w (natCast_one_notMem _) h_split]
  · rw [not_not] at h_split
    by_cases h_q : w.q = (w.below (maximalRealSubfield E)).q
    · rw [hη.apply_of_ramified w h_split h_q, hε.apply_of_ramified w h_split h_q]
    · rw [hη.apply_of_inert w hv h_split h_q,
        hε.apply_of_inert w (natCast_one_notMem _) h_split h_q]

lemma IsRelSymbol.apply_prime_mem {ℓ : ℕ} {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol ℓ E η) (v : FinPlace (maximalRealSubfield E)) :
    η v.asIdeal = 0 ∨ η v.asIdeal = 1 ∨ η v.asIdeal = -1 := by
  by_cases hv : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal
  · exact Or.inl (hη.apply_of_dvd v hv)
  · obtain ⟨w, rfl⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield E) E) v
    by_cases h_split : star w ≠ w
    · exact Or.inr (Or.inl (hη.apply_of_split w hv h_split))
    · rw [not_not] at h_split
      by_cases h_q : w.q = (w.below (maximalRealSubfield E)).q
      · exact Or.inl (hη.apply_of_ramified w h_split h_q)
      · exact Or.inr (Or.inr (hη.apply_of_inert w hv h_split h_q))

lemma IsRelSymbol.exists_ramified_of_apply_eq_zero {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hε : IsRelSymbol 1 E ε) (v : FinPlace (maximalRealSubfield E)) (h0 : ε v.asIdeal = 0) :
    ∃ w : FinPlace E, w.below (maximalRealSubfield E) = v ∧ star w = w ∧ w.q = v.q := by
  obtain ⟨w, rfl⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield E) E) v
  by_cases h_split : star w ≠ w
  · exfalso
    have h1 := hε.apply_of_split w (natCast_one_notMem _) h_split
    rw [h1] at h0
    norm_num at h0
  · rw [not_not] at h_split
    by_cases h_q : w.q = (w.below (maximalRealSubfield E)).q
    · exact ⟨w, rfl, h_split, h_q⟩
    · exfalso
      have h1 := hε.apply_of_inert w (natCast_one_notMem _) h_split h_q
      rw [h1] at h0
      norm_num at h0

lemma IsRelSymbol.apply_eq_zero_of_mem {ℓ e : ℕ} {η ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol ℓ E η) (hε : IsRelSymbol 1 E ε)
    {T : Finset (Ideal (𝓞 (maximalRealSubfield E)))} (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥)
    (hT_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
      ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0)))
    {P : Ideal (𝓞 (maximalRealSubfield E))} (hP : P ∈ T) : η P = 0 := by
  let v : FinPlace (maximalRealSubfield E) := ⟨P, (hT P hP).1, (hT P hP).2⟩
  rcases (hT_mem v).1 hP with hv | ⟨_, hε0⟩
  · exact hη.apply_of_dvd v hv
  · obtain ⟨w, hw, hs, hq⟩ := hε.exists_ramified_of_apply_eq_zero v hε0
    have h1 := hη.apply_of_ramified w hs (by rw [hw]; exact hq)
    rwa [hw] at h1

lemma IsRelSymbol.pow_eq_relChar_of_prime {ℓ e : ℕ} {η ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol ℓ E η) (hε : IsRelSymbol 1 E ε)
    {T : Finset (Ideal (𝓞 (maximalRealSubfield E)))}
    (hT_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
      ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0)))
    (v : FinPlace (maximalRealSubfield E)) (hv : v.asIdeal ∉ T) :
    η v.asIdeal ^ (e + 1) = relChar ε e v.asIdeal := by
  have hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal := fun h ↦ hv ((hT_mem v).2 (Or.inl h))
  rw [hη.apply_eq_of_notMem hε v hl]
  unfold relChar
  by_cases he : Even e
  · simp only [he, ↓reduceIte]
    have ho : Odd (e + 1) := he.add_one
    rcases hε.apply_prime_mem v with h | h | h
    · rw [h, zero_pow (Nat.succ_ne_zero e)]
    · rw [h, one_pow]
    · rw [h, ho.neg_one_pow]
  · simp only [he, ↓reduceIte]
    have ho : Odd e := Nat.not_even_iff_odd.1 he
    have hev : Even (e + 1) := ho.add_one
    rcases hε.apply_prime_mem v with h | h | h
    · exact absurd ((hT_mem v).2 (Or.inr ⟨ho, h⟩)) hv
    · rw [h, one_pow]
    · rw [h, hev.neg_one_pow]

lemma IsRelSymbol.pow_eq_relChar {ℓ e : ℕ} {η ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol ℓ E η) (hε : IsRelSymbol 1 E ε)
    {T : Finset (Ideal (𝓞 (maximalRealSubfield E)))}
    (hT_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
      ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0)))
    (I : Ideal (𝓞 (maximalRealSubfield E))) (hI : I ≠ ⊥) (hTI : ∀ P ∈ T, ¬P ∣ I) :
    η I ^ (e + 1) = relChar ε e I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ J hJ =>
    obtain rfl : J = 1 := isUnit_iff_eq_one.1 hJ
    rw [map_one, one_pow]
    unfold relChar
    split_ifs
    · exact (map_one ε).symm
    · rfl
  | h₃ J P hJ hP ih =>
    have hP_bot : P ≠ ⊥ := hP.ne_zero
    have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_bot).1 hP
    have hPT : P ∉ T := fun hm ↦ hTI P hm (dvd_mul_right P J)
    have ihJ : η J ^ (e + 1) = relChar ε e J :=
      ih hJ fun Q hQ hd ↦ hTI Q hQ (hd.mul_left P)
    have ihP : η P ^ (e + 1) = relChar ε e P :=
      hη.pow_eq_relChar_of_prime hε hT_mem ⟨P, hP_prime, hP_bot⟩ hPT
    rw [map_mul, mul_pow, ihJ, ihP, relChar_mul]

/-- The Euler factors between `L_S(-e, ε^(e+1))` and the primitive `L`-value `L(-e, relChar ε e)`. -/
theorem isDirichletValue_pow_of_relChar {ℓ e : ℕ} {η ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol ℓ E η) (hε : IsRelSymbol 1 E ε)
    {T : Finset (Ideal (𝓞 (maximalRealSubfield E)))} (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥)
    (hT_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
      ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0)))
    {z : ℂ} (hz : IsDirichletValue (fun I ↦ ((relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) z) :
    IsDirichletValue (fun I ↦ ((η I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ))
      ((∏ P ∈ T, (1 - ((relChar ε e P : ℤ) : ℂ) * (Ideal.absNorm P : ℂ) ^ e)) * z) := by
  have key := IsDirichletValue.remove_primes T hT
    (c := fun I ↦ ((relChar ε e I : ℤ) : ℂ))
    (fun P _ J ↦ by rw [relChar_mul, Int.cast_mul]) hz
  simp only [neg_neg, Complex.cpow_natCast] at key
  refine key.congr fun I hI ↦ ?_
  by_cases h : ∃ P ∈ T, P ∣ I
  · simp only [h, ↓reduceIte]
    obtain ⟨P, hP, J, rfl⟩ := h
    rw [map_mul, hη.apply_eq_zero_of_mem hε hT hT_mem hP, zero_mul, Int.cast_zero,
      zero_pow (Nat.succ_ne_zero e)]
  · simp only [h, ↓reduceIte]
    rw [← hη.pow_eq_relChar hε hT_mem I hI fun P hP hd ↦ h ⟨P, hP, hd⟩, Int.cast_pow]

/-- Indicator of the ideals of `E⁺` in class `p ∈ (ℤ/ℓ^b)ˣ × {±1}`. -/
def classCoeff (ℓ : ℕ) (η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ) (b : ℕ)
    (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) (I : Ideal (𝓞 (maximalRealSubfield E))) : ℂ :=
  by
    classical
    exact if η I = ((p.2 : ℤˣ) : ℤ) ∧
        (Ideal.absNorm I : ZMod (ℓ ^ b)) = ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b))
      then 1 else 0

/-- **The congruence of Deligne and Ribet (1980, Theorem (0.4))** for the layer `E(μ_{ℓ^b}) / E⁺`. -/
def DeligneRibetStatement (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] (b e n : ℕ) : Prop :=
  n ≤ b → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
  ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
    (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
    (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
  ∀ z₀ zₑ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ,
    (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z₀ p)) →
    (∀ p, IsDirichletValue (classCoeff ℓ η b p) (-(e : ℂ)) (zₑ p)) →
  ∀ h : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ, ∃ (a : ℤ) (c : ℕ), ¬ℓ ∣ c ∧
    (c : ℂ) * (∑ p, (h p : ℂ) * (((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e *
        (z₀ p - (𝔮.q : ℂ) * z₀ (p * q₀⁻¹)) -
      ∑ p, (h p : ℂ) * (zₑ p - (𝔮.q : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹))) = (ℓ : ℂ) ^ n * a

lemma dvd_absNorm_of_natCast_mem {F : Type} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    (v : FinPlace F) (h : (p : 𝓞 F) ∈ v.asIdeal) : p ∣ v.q := by
  have h_le : Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 h
  have h_dvd : v.q ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) :=
    Ideal.absNorm_dvd_absNorm_of_le h_le
  rw [Ideal.absNorm_span_singleton] at h_dvd
  have h_norm : (Algebra.norm ℤ ((p : ℕ) : 𝓞 F)).natAbs = p ^ Module.finrank ℚ F := by
    rw [show ((p : ℕ) : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [h_norm] at h_dvd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 h_dvd
  have hq := v.one_lt_q
  rw [hk] at hq ⊢
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp at hq
  · exact dvd_pow_self p hk0.ne'

/-- If `η I ≠ 0` for a nonzero ideal `I` of `E⁺`, then `η I ∈ {1, -1}` and `ℓ ∤ N(I)`. -/
lemma IsRelSymbol.exists_class_of_ne_zero {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) (b : ℕ)
    {I : Ideal (𝓞 (maximalRealSubfield E))} (hI : I ≠ ⊥) (hηI : η I ≠ 0) :
    ∃ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
      ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (Ideal.absNorm I : ZMod (ℓ ^ b)) ∧
      ((p.2 : ℤˣ) : ℤ) = η I := by
  have h_prime : ℓ.Prime := Fact.out
  have h_pm : ∀ J : Ideal (𝓞 (maximalRealSubfield E)), J ≠ ⊥ → η J ≠ 0 →
      (∃ u : ℤˣ, (u : ℤ) = η J) ∧ ¬ℓ ∣ Ideal.absNorm J := by
    intro J hJ hηJ
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hJ
    | h₂ K hK =>
      obtain rfl : K = 1 := isUnit_iff_eq_one.1 hK
      refine ⟨⟨1, by rw [map_one]; rfl⟩, ?_⟩
      simpa only [map_one] using h_prime.not_dvd_one
    | h₃ K P hK hP ih =>
      have hP_bot : P ≠ ⊥ := hP.ne_zero
      have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_bot).1 hP
      have hηK : η K ≠ 0 := fun h ↦ hηJ (by rw [map_mul, h, mul_zero])
      have hηP : η P ≠ 0 := fun h ↦ hηJ (by rw [map_mul, h, zero_mul])
      obtain ⟨⟨uK, huK⟩, hndK⟩ := ih hK hηK
      let v : FinPlace (maximalRealSubfield E) := ⟨P, hP_prime, hP_bot⟩
      obtain ⟨uP, huP⟩ : ∃ u : ℤˣ, (u : ℤ) = η P := by
        rcases hη.apply_prime_mem v with h0 | h1 | hneg
        · exact absurd h0 hηP
        · exact ⟨1, by simpa using h1.symm⟩
        · exact ⟨-1, by simpa using hneg.symm⟩
      have hndP : ¬ℓ ∣ Ideal.absNorm P := by
        intro hd
        have h_mem_int : ((ℓ : ℕ) : 𝓞 (maximalRealSubfield E)) ∈ P := by
          have : P.IsMaximal := hP_prime.isMaximal hP_bot
          let : Field (𝓞 (maximalRealSubfield E) ⧸ P) := Ideal.Quotient.field P
          have h_zero : ((ℓ : ℕ) : 𝓞 (maximalRealSubfield E) ⧸ P) = 0 := by
            have h_dvd_card : ℓ ∣ Nat.card (𝓞 (maximalRealSubfield E) ⧸ P) := by
              rwa [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
            have h_fin : Finite (𝓞 (maximalRealSubfield E) ⧸ P) := by
              have h_pos : 0 < Ideal.absNorm P :=
                Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hP_bot)
              rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h_pos
              exact Nat.finite_of_card_ne_zero h_pos.ne'
            obtain ⟨q, hq⟩ := CharP.exists (𝓞 (maximalRealSubfield E) ⧸ P)
            have hq_pos : 0 < q := by
              rcases Nat.eq_zero_or_pos q with rfl | hp
              · exfalso
                have : CharZero (𝓞 (maximalRealSubfield E) ⧸ P) := CharP.charP_to_charZero _
                exact not_finite (𝓞 (maximalRealSubfield E) ⧸ P)
              · exact hp
            have : CharP (𝓞 (maximalRealSubfield E) ⧸ P) q := hq
            have hq_prime : q.Prime :=
              (CharP.char_is_prime_or_zero (𝓞 (maximalRealSubfield E) ⧸ P) q).resolve_right hq_pos.ne'
            let : Fintype (𝓞 (maximalRealSubfield E) ⧸ P) := Fintype.ofFinite _
            obtain ⟨r, _, hr⟩ := FiniteField.card (𝓞 (maximalRealSubfield E) ⧸ P) q
            rw [Nat.card_eq_fintype_card, hr] at h_dvd_card
            have hq_eq : ℓ = q :=
              (Nat.prime_dvd_prime_iff_eq h_prime hq_prime).1 (h_prime.dvd_of_dvd_pow h_dvd_card)
            rw [hq_eq]
            exact (hq.cast_eq_zero_iff q).2 dvd_rfl
          exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h_zero)
        exact hηP (hη.apply_of_dvd v h_mem_int)
      refine ⟨⟨uP * uK, by simp [huP, huK, map_mul]⟩, ?_⟩
      rw [map_mul]
      exact h_prime.not_dvd_mul hndP hndK
  obtain ⟨⟨u₂, hu₂⟩, hnd⟩ := h_pm I hI hηI
  have h_cop : Nat.Coprime (Ideal.absNorm I) (ℓ ^ b) :=
    (h_prime.coprime_iff_not_dvd.2 hnd).symm.pow_right b
  let u₁ : (ZMod (ℓ ^ b))ˣ := ZMod.unitOfCoprime (Ideal.absNorm I) h_cop
  refine ⟨(u₁, u₂), ?_, hu₂⟩
  exact ZMod.coe_unitOfCoprime (Ideal.absNorm I) h_cop

/-- Summing `p.2 ^ (e + 1) * (zₑ p - N𝔮^(e+1) zₑ (p q₀⁻¹))` over `p ∈ (ℤ/ℓ^b)ˣ × {±1}` gives
`(1 - η(𝔮)^(e+1) N𝔮^(e+1)) * Λ`. -/
theorem sum_smoothed_eq {ℓ b e : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {zₑ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hzₑ : ∀ p, IsDirichletValue (classCoeff ℓ η b p) (-(e : ℂ)) (zₑ p))
    {Λ : ℂ} (hΛ : IsDirichletValue (fun I ↦ ((η I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ)) Λ) :
    ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, (((p.2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) *
        (zₑ p - (𝔮.q : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹)) =
      (1 - ((η 𝔮.asIdeal : ℤ) : ℂ) ^ (e + 1) * (𝔮.q : ℂ) ^ (e + 1)) * Λ := by
  classical
  have hk : (-(e : ℂ)) ≠ 1 := by
    intro h
    have h_re := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at h_re
    linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have h_sum : ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, (((p.2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) * zₑ p = Λ := by
    have h1 : IsDirichletValue (fun I ↦ ∑ p ∈ (Finset.univ : Finset ((ZMod (ℓ ^ b))ˣ × ℤˣ)),
        (((p.2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) * classCoeff ℓ η b p I) (-(e : ℂ))
        (∑ p ∈ (Finset.univ : Finset ((ZMod (ℓ ^ b))ˣ × ℤˣ)),
          (((p.2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) * zₑ p) :=
      IsDirichletValue.sum Finset.univ fun p _ ↦ (hzₑ p).const_mul _
    refine (h1.congr (c' := fun I ↦ ((η I : ℤ) : ℂ) ^ (e + 1)) fun I hI ↦ ?_).unique hk hΛ
    by_cases hηI : η I = 0
    · rw [hηI, Int.cast_zero, zero_pow (Nat.succ_ne_zero e)]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have h_coeff : classCoeff ℓ η b p I = 0 := by
        simp [classCoeff, hηI, (Units.ne_zero p.2).symm]
      rw [h_coeff, mul_zero]
    · obtain ⟨p₀, hp₁, hp₂⟩ := hη.exists_class_of_ne_zero b hI hηI
      rw [Finset.sum_eq_single p₀]
      · have h_coeff : classCoeff ℓ η b p₀ I = 1 := by
          simp [classCoeff, hp₁, hp₂]
        rw [h_coeff, mul_one, hp₂]
      · intro p _ hp
        have h_coeff : classCoeff ℓ η b p I = 0 := by
          have h_not : ¬(η I = ((p.2 : ℤˣ) : ℤ) ∧
              (Ideal.absNorm I : ZMod (ℓ ^ b)) = ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b))) := by
            rintro ⟨hc1, hc2⟩
            exact hp (Prod.ext (Units.ext (hc2.symm.trans hp₁.symm))
              (Units.ext (hc1.symm.trans hp₂.symm)))
          simp [classCoeff, h_not]
        rw [h_coeff, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  have h_shift : ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, (((p.2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹) =
      ((η 𝔮.asIdeal : ℤ) : ℂ) ^ (e + 1) * Λ := by
    rw [← h_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight q₀⁻¹) _ _ fun p ↦ ?_
    change (((p.2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹) =
      ((η 𝔮.asIdeal : ℤ) : ℂ) ^ (e + 1) *
        (((((p * q₀⁻¹).2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹))
    rw [← mul_assoc, ← mul_pow, ← Int.cast_mul, ← hq₂]
    have h_unit : ((q₀.2 : ℤˣ) : ℤ) * (((p * q₀⁻¹).2 : ℤˣ) : ℤ) = (p.2 : ℤ) := by
      have hq_sq : (q₀.2 : ℤ) * (q₀.2 : ℤ) = 1 := by
        rcases Int.units_eq_one_or q₀.2 with h | h <;> simp [h]
      simp only [Prod.snd_mul, Prod.snd_inv, Units.val_mul, Int.units_inv_eq_self]
      linear_combination (p.2 : ℤ) * hq_sq
    rw [h_unit]
  calc ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, (((p.2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) *
          (zₑ p - (𝔮.q : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹))
      = (∑ p, (((p.2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) * zₑ p) -
          (𝔮.q : ℂ) ^ (e + 1) * ∑ p, (((p.2 : ℤˣ) : ℤ) : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ = Λ - (𝔮.q : ℂ) ^ (e + 1) * (((η 𝔮.asIdeal : ℤ) : ℂ) ^ (e + 1) * Λ) := by
        rw [h_sum, h_shift]
    _ = _ := by ring

/-- **M2 Reduction 1 (`ERH-RESEARCH.md` `## M2`):** for `e ≠ 0`, `DeligneRibetStatement ℓ E 0 e 0`
**alone** (with **ZERO `BrumerStarkStatement`** and **ZERO `r > [E⁺ : ℚ] + 1`** condition on `𝔮`!)
implies `ℓ`-integrality of `(1 - η(𝔮)^(e+1) N𝔮^(e+1)) * Λ`: at `b = 0`, `ℓ ^ 0 = 1`, so every
`p.1 ∈ (ZMod 1)ˣ` has `p.1.val = 0`, and `0 ^ e = 0` annihilates the entire `z₀` sum identically. -/
theorem exists_natCast_mul_smoothed_eq_intCast {ℓ e : ℕ} [New.ThePrime ℓ] (he : e ≠ 0)
    (hDR : DeligneRibetStatement ℓ E 0 e 0)
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ 0))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ 0))ˣ) : ZMod (ℓ ^ 0)) = (𝔮.q : ZMod (ℓ ^ 0)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z₀ zₑ : (ZMod (ℓ ^ 0))ˣ × ℤˣ → ℂ}
    (hz₀ : ∀ p, IsDirichletValue (classCoeff ℓ η 0 p) 0 (z₀ p))
    (hzₑ : ∀ p, IsDirichletValue (classCoeff ℓ η 0 p) (-(e : ℂ)) (zₑ p))
    {Λ : ℂ} (hΛ : IsDirichletValue (fun I ↦ ((η I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ)) Λ) :
    ∃ (a : ℤ) (c : ℕ), ¬ℓ ∣ c ∧
      (c : ℂ) * ((1 - ((η 𝔮.asIdeal : ℤ) : ℂ) ^ (e + 1) * (𝔮.q : ℂ) ^ (e + 1)) * Λ) = a := by
  obtain ⟨a, c, hc, h_eq⟩ := hDR le_rfl η hη 𝔮 q₀ hq₁ hq₂ z₀ zₑ hz₀ hzₑ
    (fun p ↦ ((p.2 : ℤˣ) : ℤ) ^ (e + 1))
  have h_first : ∑ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ((((p.2 : ℤˣ) : ℤ) ^ (e + 1) : ℤ) : ℂ) *
      ((((p.1 : (ZMod (ℓ ^ 0))ˣ) : ZMod (ℓ ^ 0)).val : ℕ) : ℂ) ^ e *
        (z₀ p - (𝔮.q : ℂ) * z₀ (p * q₀⁻¹)) = 0 := by
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hval : ((p.1 : (ZMod (ℓ ^ 0))ˣ) : ZMod (ℓ ^ 0)).val = 0 := by
      have h1 : (ℓ ^ 0 : ℕ) = 1 := pow_zero ℓ
      exact Nat.lt_one_iff.1 (h1 ▸ ZMod.val_lt _)
    rw [hval, Nat.cast_zero, zero_pow he, mul_zero, zero_mul]
  have h_second : ∑ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ((((p.2 : ℤˣ) : ℤ) ^ (e + 1) : ℤ) : ℂ) *
      (zₑ p - (𝔮.q : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹)) =
        (1 - ((η 𝔮.asIdeal : ℤ) : ℂ) ^ (e + 1) * (𝔮.q : ℂ) ^ (e + 1)) * Λ := by
    rw [← sum_smoothed_eq hη hq₂ hzₑ hΛ]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Int.cast_pow]
  rw [h_first, zero_sub, h_second, pow_zero, one_mul] at h_eq
  refine ⟨-a, c, hc, ?_⟩
  push_cast
  linear_combination -h_eq

/-- A rational number with nonnegative `p`-adic valuation at every prime `p` is an integer. -/
theorem exists_int_cast_eq_of_forall_padicValRat_nonneg {x : ℚ}
    (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p x) : ∃ n : ℤ, (n : ℚ) = x := by
  by_cases hd : x.den = 1
  · exact ⟨x.num, (Rat.den_eq_one_iff x).1 hd⟩
  · exfalso
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    have : Fact p.Prime := ⟨hp⟩
    have h1 := h p hp
    have h_num : padicValInt p x.num = 0 := by
      refine padicValInt.eq_zero_of_not_dvd fun hdvd ↦ ?_
      have h2 : p ∣ x.num.natAbs := Int.natCast_dvd.1 hdvd
      have h3 : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h2 hpd
      rw [x.reduced] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
    have h_den : 1 ≤ multiplicity p x.den := one_le_multiplicity_of_dvd x.den_nz hpd
    rw [padicValRat_def, h_num] at h1
    omega

/-- Euler factors at nonzero primes of `E⁺` are nonzero for `e ≠ 0`. -/
lemma prod_relEuler_ne_zero {e : ℕ} {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hε : IsRelSymbol 1 E ε) (he : e ≠ 0)
    {T : Finset (Ideal (𝓞 (maximalRealSubfield E)))} (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) :
    ∏ P ∈ T, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun P hP h0 ↦ ?_
  let v : FinPlace (maximalRealSubfield E) := ⟨P, (hT P hP).1, (hT P hP).2⟩
  have hv1 : (1 : ℚ) < (Ideal.absNorm P : ℚ) := mod_cast v.one_lt_q
  have hv_pow : (1 : ℚ) < (Ideal.absNorm P : ℚ) ^ e := one_lt_pow₀ hv1 he
  have h_eq : (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e = 1 := (sub_eq_zero.1 h0).symm
  have h_le : |(relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e| = 1 := by rw [h_eq, abs_one]
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℚ) < (Ideal.absNorm P : ℚ) ^ e)] at h_le
  have h_rc_ne : (relChar ε e P : ℚ) ≠ 0 := fun hz ↦ by simp [hz] at h_eq
  have h_abs_eq : |(relChar ε e P : ℚ)| = 1 := by
    unfold relChar at h_rc_ne ⊢
    split_ifs at h_rc_ne ⊢
    · rcases hε.apply_prime_mem v with h | h | h
      · exact absurd (by simpa [v] using h) h_rc_ne
      · simp [v, h]
      · simp [v, h]
    · simp
  rw [h_abs_eq, one_mul] at h_le
  linarith

/-- Euler factors at primes above `ℓ` are `ℓ`-adic units for `e ≠ 0`, so `T` and `T₁` have the same
`ℓ`-adic valuation. -/
theorem padicValRat_prod_relEuler_eq {ℓ e : ℕ} [New.ThePrime ℓ]
    {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hε : IsRelSymbol 1 E ε) (he : e ≠ 0)
    {T T₁ : Finset (Ideal (𝓞 (maximalRealSubfield E)))}
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥)
    (hT_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
      ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0)))
    (hT₁ : ∀ P ∈ T₁, P.IsPrime ∧ P ≠ ⊥)
    (hT₁_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T₁ ↔
      (Odd e ∧ ε v.asIdeal = 0)) :
    padicValRat ℓ (∏ P ∈ T, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) =
      padicValRat ℓ (∏ P ∈ T₁, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) := by
  classical
  have h_prime : ℓ.Prime := Fact.out
  let Eu (S : Finset (Ideal (𝓞 (maximalRealSubfield E)))) : ℚ :=
    ∏ P ∈ S, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)
  have h_sub : T₁ ⊆ T := fun P hP ↦
    (hT_mem ⟨P, (hT₁ P hP).1, (hT₁ P hP).2⟩).2 (Or.inr ((hT₁_mem ⟨P, (hT₁ P hP).1, (hT₁ P hP).2⟩).1 hP))
  have h_split : Eu T = Eu (T \ T₁) * Eu T₁ := (Finset.prod_sdiff h_sub).symm
  have h_unit : padicValRat ℓ (Eu (T \ T₁)) = 0 := by
    have h_factor (P : Ideal (𝓞 (maximalRealSubfield E))) (hP : P ∈ T \ T₁) :
        padicValRat ℓ ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) = 0 := by
      have hP_T : P ∈ T := (Finset.mem_sdiff.1 hP).1
      have hP_nT₁ : P ∉ T₁ := (Finset.mem_sdiff.1 hP).2
      let v : FinPlace (maximalRealSubfield E) := ⟨P, (hT P hP_T).1, (hT P hP_T).2⟩
      have h_mem_ℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal :=
        ((hT_mem v).1 hP_T).resolve_right fun h ↦ hP_nT₁ ((hT₁_mem v).2 h)
      have h_dvd_q : ℓ ∣ Ideal.absNorm P := dvd_absNorm_of_natCast_mem h_prime v h_mem_ℓ
      have h_dvd_pow : (ℓ : ℤ) ∣ (Ideal.absNorm P : ℤ) ^ e :=
        Int.natCast_dvd_natCast.2 (h_dvd_q.trans (dvd_pow_self _ he))
      let z : ℤ := 1 - relChar ε e P * (Ideal.absNorm P : ℤ) ^ e
      have h_ndvd : ¬(ℓ : ℤ) ∣ z := by
        intro hdz
        have h1 : (ℓ : ℤ) ∣ (1 : ℤ) := by
          have := dvd_add hdz (dvd_mul_of_dvd_right h_dvd_pow (relChar ε e P))
          simpa [z] using this
        exact h_prime.not_dvd_one (Int.natCast_dvd_natCast.1 h1)
      have hz_cast : ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) = (z : ℚ) := by
        simp [z]
      rw [hz_cast, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h_ndvd, Nat.cast_zero]
    have h_ne (P : Ideal (𝓞 (maximalRealSubfield E))) (hP : P ∈ T \ T₁) :
        ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) ≠ 0 := by
      have hP_T : P ∈ T := (Finset.mem_sdiff.1 hP).1
      have := prod_relEuler_ne_zero hε he (T := {P}) (by simpa using hT P hP_T)
      simpa using this
    have h_prod_zero (S' : Finset (Ideal (𝓞 (maximalRealSubfield E))))
        (hS' : S' ⊆ T \ T₁) : padicValRat ℓ (Eu S') = 0 := by
      induction S' using Finset.induction_on with
      | empty => simp [Eu]
      | insert P S'' hPS'' ih =>
        have hP_mem : P ∈ T \ T₁ := hS' (Finset.mem_insert_self P S'')
        have hS''_sub : S'' ⊆ T \ T₁ := fun Q hQ ↦ hS' (Finset.mem_insert_of_mem hQ)
        have hP_ne : ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) ≠ 0 :=
          h_ne P hP_mem
        have hS''_ne : Eu S'' ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun Q hQ ↦ h_ne Q (hS''_sub hQ)
        rw [show Eu (insert P S'') = ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) *
            Eu S'' from Finset.prod_insert hPS'',
          padicValRat.mul hP_ne hS''_ne, h_factor P hP_mem, ih hS''_sub, add_zero]
    exact h_prod_zero (T \ T₁) (Finset.Subset.refl _)
  have hEuT0 : Eu T ≠ 0 := prod_relEuler_ne_zero hε he hT
  have hEuT₁0 : Eu T₁ ≠ 0 := prod_relEuler_ne_zero hε he hT₁
  have hEuD0 : Eu (T \ T₁) ≠ 0 := fun h ↦ hEuT0 (by rw [h_split, h, zero_mul])
  rw [show padicValRat ℓ (∏ P ∈ T, _) = padicValRat ℓ (Eu T) from rfl,
    h_split, padicValRat.mul hEuD0 hEuT₁0, h_unit, zero_add]

/-- **M2 Reduction 1 (`ℓ`-integrality of smoothed `L`-value from `DeligneRibetStatement ℓ E 0 e 0`
alone, with ZERO `BrumerStarkStatement` and ZERO `r > [E⁺ : ℚ] + 1`).** -/
theorem padicValRat_smoothed_relValue_nonneg {ℓ e : ℕ} [New.ThePrime ℓ]
    {η ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol ℓ E η) (hε : IsRelSymbol 1 E ε) (he : e ≠ 0)
    (hDR : DeligneRibetStatement ℓ E 0 e 0)
    {T T₁ : Finset (Ideal (𝓞 (maximalRealSubfield E)))}
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥)
    (hT_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
      ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0)))
    (hT₁ : ∀ P ∈ T₁, P.IsPrime ∧ P ≠ ⊥)
    (hT₁_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T₁ ↔
      (Odd e ∧ ε v.asIdeal = 0))
    {z₀ zₑ : (ZMod (ℓ ^ 0))ˣ × ℤˣ → ℂ}
    (hz₀ : ∀ p, IsDirichletValue (classCoeff ℓ η 0 p) 0 (z₀ p))
    (hzₑ : ∀ p, IsDirichletValue (classCoeff ℓ η 0 p) (-(e : ℂ)) (zₑ p))
    {L : ℚ} (hL0 : L ≠ 0)
    (hL : IsDirichletValue (fun I ↦ ((relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) (L : ℂ))
    (𝔮 : FinPlace (maximalRealSubfield E)) (h𝔮ε : ε 𝔮.asIdeal ≠ 0)
    (h𝔮l : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) :
    0 ≤ padicValRat ℓ ((((𝔮.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) *
      (∏ P ∈ T₁, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) * L) := by
  have hη𝔮 : η 𝔮.asIdeal = ε 𝔮.asIdeal := hη.apply_eq_of_notMem hε 𝔮 h𝔮l
  obtain ⟨q₀, hq₁, hq₂⟩ := hη.exists_class_of_ne_zero 0 𝔮.ne_bot (hη𝔮 ▸ h𝔮ε)
  have hΛ := isDirichletValue_pow_of_relChar hη hε hT hT_mem hL
  obtain ⟨a, c, hc, h_eq⟩ := exists_natCast_mul_smoothed_eq_intCast he hDR hη hq₁ hq₂ hz₀ hzₑ hΛ
  set x : ℤ := 1 - ε 𝔮.asIdeal ^ (e + 1) * (𝔮.q : ℤ) ^ (e + 1) with hx
  set Eu : Finset (Ideal (𝓞 (maximalRealSubfield E))) → ℚ := fun S ↦
    ∏ P ∈ S, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) with hEu
  have h_rat : (c : ℚ) * ((x : ℚ) * (Eu T * L)) = a := by
    have h1 : (((c : ℚ) * ((x : ℚ) * (Eu T * L)) : ℚ) : ℂ) = ((a : ℚ) : ℂ) := by
      rw [hη𝔮] at h_eq
      simp only [hx, hEu]
      push_cast
      linear_combination h_eq
    exact_mod_cast h1
  have hq1 : (1 : ℤ) < (𝔮.q : ℤ) := mod_cast 𝔮.one_lt_q
  have hε_sq : ε 𝔮.asIdeal ^ 2 = 1 := by
    rcases hε.apply_prime_mem 𝔮 with h | h | h
    · exact absurd h h𝔮ε
    · rw [h, one_pow]
    · rw [h]; norm_num
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 : ε 𝔮.asIdeal ^ (e + 1) * (𝔮.q : ℤ) ^ (e + 1) = 1 := by rw [hx] at h0; omega
    have h2 : ((𝔮.q : ℤ) ^ (e + 1)) ∣ 1 := Dvd.intro_left _ h1
    have h3 : (1 : ℤ) < (𝔮.q : ℤ) ^ (e + 1) := one_lt_pow₀ hq1 (Nat.succ_ne_zero e)
    have h4 := Int.le_of_dvd one_pos h2
    omega
  have hEuT0 : Eu T ≠ 0 := prod_relEuler_ne_zero hε he hT
  have hEuT₁0 : Eu T₁ ≠ 0 := prod_relEuler_ne_zero hε he hT₁
  have hc0 : (c : ℚ) ≠ 0 := fun h ↦ hc ((by exact_mod_cast h : c = 0) ▸ dvd_zero ℓ)
  have h_val : 0 ≤ padicValRat ℓ ((x : ℚ) * (Eu T * L)) := by
    have h1 : padicValRat ℓ ((c : ℚ) * ((x : ℚ) * (Eu T * L))) = padicValRat ℓ (a : ℚ) := by
      rw [h_rat]
    rw [padicValRat.mul hc0 (mul_ne_zero (Int.cast_ne_zero.2 hx0) (mul_ne_zero hEuT0 hL0)),
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hc, Nat.cast_zero, zero_add,
      padicValRat.of_int] at h1
    rw [h1]
    exact Int.natCast_nonneg _
  have h_EuT : padicValRat ℓ (Eu T) = padicValRat ℓ (Eu T₁) :=
    padicValRat_prod_relEuler_eq hε he hT hT_mem hT₁ hT₁_mem
  obtain ⟨y, hy⟩ : x ∣ (𝔮.q : ℤ) ^ (2 * (e + 1)) - 1 := by
    refine ⟨-(1 + ε 𝔮.asIdeal ^ (e + 1) * (𝔮.q : ℤ) ^ (e + 1)), ?_⟩
    have h_sq : (ε 𝔮.asIdeal ^ (e + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hε_sq, one_pow]
    rw [hx]
    linear_combination (-(𝔮.q : ℤ) ^ (2 * (e + 1))) * h_sq
  have hW0 : (𝔮.q : ℤ) ^ (2 * (e + 1)) - 1 ≠ 0 := by
    have h3 : (1 : ℤ) < (𝔮.q : ℤ) ^ (2 * (e + 1)) := one_lt_pow₀ hq1 (by omega)
    omega
  have hy0 : y ≠ 0 := fun h ↦ hW0 (by rw [hy, h, mul_zero])
  have hx' : (x : ℚ) ≠ 0 := Int.cast_ne_zero.2 hx0
  have hy' : (y : ℚ) ≠ 0 := Int.cast_ne_zero.2 hy0
  have h_final : (((𝔮.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) * Eu T₁ * L =
      (y : ℚ) * ((x : ℚ) * (Eu T₁ * L)) := by
    rw [hy]
    push_cast
    ring
  rw [padicValRat.mul hx' (mul_ne_zero hEuT0 hL0), padicValRat.mul hEuT0 hL0, h_EuT] at h_val
  rw [h_final, padicValRat.mul hy' (mul_ne_zero hx' (mul_ne_zero hEuT₁0 hL0)),
    padicValRat.mul hx' (mul_ne_zero hEuT₁0 hL0), padicValRat.mul hEuT₁0 hL0, padicValRat.of_int]
  have := Int.natCast_nonneg (padicValInt ℓ y)
  omega

/-- The natural number `|(q₁^(2(e+1)) - 1) (q₂^(2(e+1)) - 1) · R · L|` (numerator of the product,
equal to its exact absolute value when the product is an integer). -/
def oddClassInt (q₁ q₂ e : ℕ) (R L : ℚ) : ℕ :=
  ((((q₁ : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) * (((q₂ : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) *
    R * L).num.natAbs

/-- **M2 Reduction 1 exact integrality of `oddClassInt` from `DeligneRibetStatement ℓ E 0 e 0`
alone (ZERO `BrumerStarkStatement`, ZERO `r > [E⁺ : ℚ] + 1`).** -/
theorem natCast_oddClassInt {e : ℕ} {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hε : IsRelSymbol 1 E ε) (he : e ≠ 0)
    (hDR : ∀ (ℓ : ℕ) [New.ThePrime ℓ], DeligneRibetStatement ℓ E 0 e 0)
    (h_sym : ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∃ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ,
      IsRelSymbol ℓ E η ∧
      (∃ T : Finset (Ideal (𝓞 (maximalRealSubfield E))), (∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) ∧
        ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
          ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0))) ∧
      (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, IsDirichletValue (classCoeff ℓ η 0 p) 0 z) ∧
      (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, IsDirichletValue (classCoeff ℓ η 0 p) (-(e : ℂ)) z))
    {T₁ : Finset (Ideal (𝓞 (maximalRealSubfield E)))} (hT₁ : ∀ P ∈ T₁, P.IsPrime ∧ P ≠ ⊥)
    (hT₁_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T₁ ↔
      (Odd e ∧ ε v.asIdeal = 0))
    {L : ℚ} (hL0 : L ≠ 0)
    (hL : IsDirichletValue (fun I ↦ ((relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) (L : ℂ))
    (𝔮₁ 𝔮₂ : FinPlace (maximalRealSubfield E)) (h𝔮₁ : ε 𝔮₁.asIdeal ≠ 0) (h𝔮₂ : ε 𝔮₂.asIdeal ≠ 0)
    (h_ne : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∉ 𝔮₁.asIdeal ∨
      (r : 𝓞 (maximalRealSubfield E)) ∉ 𝔮₂.asIdeal) :
    ((oddClassInt 𝔮₁.q 𝔮₂.q e
        (∏ P ∈ T₁, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) L : ℕ) : ℚ) =
      |(((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) * (((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) *
        (∏ P ∈ T₁, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) * L| := by
  set R : ℚ := ∏ P ∈ T₁, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) with hR
  set W₁ : ℤ := (𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 with hW₁
  set W₂ : ℤ := (𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 with hW₂
  have hR0 : R ≠ 0 := prod_relEuler_ne_zero hε he hT₁
  have hW_ne (𝔮 : FinPlace (maximalRealSubfield E)) : (𝔮.q : ℤ) ^ (2 * (e + 1)) - 1 ≠ 0 := by
    have h1 : (1 : ℤ) < (𝔮.q : ℤ) ^ (2 * (e + 1)) :=
      one_lt_pow₀ (mod_cast 𝔮.one_lt_q) (by omega)
    omega
  have hW₁0 : (W₁ : ℚ) ≠ 0 := Int.cast_ne_zero.2 (hW_ne 𝔮₁)
  have hW₂0 : (W₂ : ℚ) ≠ 0 := Int.cast_ne_zero.2 (hW_ne 𝔮₂)
  obtain ⟨n, hn⟩ := exists_int_cast_eq_of_forall_padicValRat_nonneg
      (x := (W₁ : ℚ) * (W₂ : ℚ) * R * L) fun ℓ hℓ ↦ by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have : New.ThePrime ℓ := ⟨⟩
    obtain ⟨η, hη, ⟨T, hT, hT_mem⟩, hz₀_ex, hzₑ_ex⟩ := h_sym ℓ
    choose z₀ hz₀ using hz₀_ex
    choose zₑ hzₑ using hzₑ_ex
    rcases h_ne ℓ hℓ with h1 | h2
    · have hv := padicValRat_smoothed_relValue_nonneg hη hε he (hDR ℓ) hT hT_mem hT₁ hT₁_mem
        hz₀ hzₑ hL0 hL 𝔮₁ h𝔮₁ h1
      have h_eq : (W₁ : ℚ) * (W₂ : ℚ) * R * L = (W₂ : ℚ) * ((W₁ : ℚ) * R * L) := by ring
      rw [h_eq, padicValRat.mul hW₂0 (mul_ne_zero (mul_ne_zero hW₁0 hR0) hL0), padicValRat.of_int]
      have h_nn : (0 : ℤ) ≤ padicValInt ℓ W₂ := Int.natCast_nonneg _
      have hv' : 0 ≤ padicValRat ℓ ((W₁ : ℚ) * R * L) := hv
      linarith
    · have hv := padicValRat_smoothed_relValue_nonneg hη hε he (hDR ℓ) hT hT_mem hT₁ hT₁_mem
        hz₀ hzₑ hL0 hL 𝔮₂ h𝔮₂ h2
      have h_eq : (W₁ : ℚ) * (W₂ : ℚ) * R * L = (W₁ : ℚ) * ((W₂ : ℚ) * R * L) := by ring
      rw [h_eq, padicValRat.mul hW₁0 (mul_ne_zero (mul_ne_zero hW₂0 hR0) hL0), padicValRat.of_int]
      have h_nn : (0 : ℤ) ≤ padicValInt ℓ W₁ := Int.natCast_nonneg _
      have hv' : 0 ≤ padicValRat ℓ ((W₂ : ℚ) * R * L) := hv
      linarith
  change ((oddClassInt 𝔮₁.q 𝔮₂.q e R L : ℕ) : ℚ) = |(W₁ : ℚ) * (W₂ : ℚ) * R * L|
  unfold oddClassInt
  rw [← hW₁, ← hW₂, ← hn]
  simp [Int.cast_abs]

/-! ## Small unramified auxiliary primes (no `(d + 1)!` factor via Reduction 1) -/

/-- Above every rational prime `p`, there is a finite place of `F` of norm at most `p ^ [F : ℚ]`. -/
lemma exists_finPlace_natCast_mem {F : Type} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime) :
    ∃ v : FinPlace F, (p : 𝓞 F) ∈ v.asIdeal ∧ v.q ≤ p ^ Module.finrank ℚ F := by
  have h_norm : (Algebra.norm ℤ ((p : ℕ) : 𝓞 F)).natAbs = p ^ Module.finrank ℚ F := by
    rw [show ((p : ℕ) : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  have h_ne_top : Ideal.span {(p : 𝓞 F)} ≠ ⊤ := by
    intro h
    have h1 : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = 1 := by rw [h, Ideal.absNorm_top]
    rw [Ideal.absNorm_span_singleton, h_norm] at h1
    have h2 : 1 < p ^ Module.finrank ℚ F := Nat.one_lt_pow Module.finrank_pos.ne' hp.one_lt
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h_ne_top
  have hpM : (p : 𝓞 F) ∈ M := hle (Ideal.mem_span_singleton_self _)
  have hM0 : M ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpM
    exact hp.ne_zero (by exact_mod_cast hpM)
  refine ⟨⟨M, hM.isPrime, hM0⟩, hpM, ?_⟩
  have h_dvd : Ideal.absNorm M ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton, h_norm] at h_dvd
  exact Nat.le_of_dvd (pow_pos hp.pos _) h_dvd

lemma eq_of_natCast_mem_of_natCast_mem {F : Type} [Field F] [NumberField F] {p r : ℕ}
    (hp : p.Prime) (hr : r.Prime) (v : FinPlace F) (hpv : (p : 𝓞 F) ∈ v.asIdeal)
    (hrv : (r : 𝓞 F) ∈ v.asIdeal) : r = p := by
  by_contra h
  have h_cop : Nat.Coprime r p := (Nat.coprime_primes hr hp).2 h
  have h_one : ((r : ℤ) * Nat.gcdA r p + (p : ℤ) * Nat.gcdB r p) = 1 := by
    have := Nat.gcd_eq_gcd_ab r p
    rw [h_cop.gcd_eq_one] at this
    exact_mod_cast this.symm
  have h1 : ((1 : ℤ) : 𝓞 F) ∈ v.asIdeal := by
    rw [← h_one]
    push_cast
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hrv) (Ideal.mul_mem_right _ _ hpv)
  rw [Int.cast_one] at h1
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

open Pointwise in
lemma complexConj_smul_asIdeal_of_star_eq {w : FinPlace E} (hw : star w = w) :
    IsCMField.complexConj E • w.asIdeal = w.asIdeal := by
  refine Ideal.ext fun x ↦ ?_
  have hx : IsCMField.complexConj E • star x = x := Subtype.ext (star_star (x : E))
  have h_iff := Ideal.smul_mem_pointwise_smul_iff (a := IsCMField.complexConj E)
    (S := w.asIdeal) (x := star x)
  rw [hx] at h_iff
  rw [h_iff, ← mem_star_place, hw]

open Pointwise in
/-- If a prime `w` of `E` satisfies `star w = w` and `w.q = (w.below E⁺).q`, then `w` ramifies in
`E / E⁺` and hence `w.asIdeal ∣ differentIdeal (𝓞 E⁺) (𝓞 E)`. -/
lemma asIdeal_dvd_differentIdeal_of_star_eq_of_q_eq {w : FinPlace E} (hs : star w = w)
    (hq : w.q = (w.below (maximalRealSubfield E)).q) :
    w.asIdeal ∣ differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) := by
  classical
  refine dvd_differentIdeal_iff.2 fun h_unr ↦ ?_
  let v : FinPlace (maximalRealSubfield E) := w.below (maximalRealSubfield E)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have h_e : w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield E)) = 1 :=
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have h_pow : v.q ^ w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E)) = w.q :=
    v.asIdeal.absNorm_pow_inertiaDeg w.asIdeal
  have h_f : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E)) = 1 :=
    Nat.pow_right_injective (Nat.succ_le_of_lt v.one_lt_q) (by simpa using h_pow.trans hq)
  have h_one : v.asIdeal.primesOver (𝓞 E) = {w.asIdeal} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨w.isPrime, inferInstance⟩, fun P hP ↦ ?_⟩
    have := hP.1
    have := hP.2
    obtain ⟨σ, hσ⟩ : ∃ σ : E ≃ₐ[maximalRealSubfield E] E, σ • w.asIdeal = P :=
      Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal P
        (E ≃ₐ[maximalRealSubfield E] E)
    have hσ_mem : σ ∈
        ({1, IsCMField.complexConj E} : Finset (E ≃ₐ[maximalRealSubfield E] E)) := by
      rw [pair_complexConj_eq_univ]
      exact Finset.mem_univ σ
    rw [Finset.mem_insert, Finset.mem_singleton] at hσ_mem
    rcases hσ_mem with rfl | rfl
    · rw [← hσ, one_smul]
    · rw [← hσ, complexConj_smul_asIdeal_of_star_eq hs]
  have h_main := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E)
    (E ≃ₐ[maximalRealSubfield E] E)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal
      (E ≃ₐ[maximalRealSubfield E] E),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (E ≃ₐ[maximalRealSubfield E] E),
    h_one, Set.ncard_singleton, h_e, h_f, IsGalois.card_aut_eq_finrank,
    Algebra.IsQuadraticExtension.finrank_eq_two] at h_main
  exact absurd h_main (by decide)

/-- A prime of `E⁺` above a rational prime not dividing `|disc E|` is unramified in `E` (`ε ≠ 0`). -/
lemma IsRelSymbol.apply_ne_zero_of_not_dvd_discr {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hε : IsRelSymbol 1 E ε) {p : ℕ} (hp : p.Prime) (hpD : ¬p ∣ (discr E).natAbs)
    (v : FinPlace (maximalRealSubfield E)) (hpv : (p : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal) :
    ε v.asIdeal ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hs, hq⟩ := hε.exists_ramified_of_apply_eq_zero v h0
  have h_dvd : w.asIdeal ∣ differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) :=
    asIdeal_dvd_differentIdeal_of_star_eq_of_q_eq hs (by rw [hw]; exact hq)
  have h1 : w.q ∣ Ideal.absNorm (differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E)) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h_dvd)
  have h2 : p ∣ v.q := dvd_absNorm_of_natCast_mem hp v hpv
  refine hpD ?_
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow (maximalRealSubfield E)
    (𝓞 (maximalRealSubfield E)) E (𝓞 E)]
  exact Dvd.dvd.mul_right ((hq ▸ h2).trans h1) _

/-- **Sharpened auxiliary primes (M2 Reduction 1 — ZERO `(d + 1)!` factor!):** for any CM field `E`
with `d = [E⁺ : ℚ]` and `D = |disc E|`, there exist two unramified primes `𝔮₁, 𝔮₂` of `E⁺` over
distinct rational primes `p₁ ≠ p₂` with `𝔮ᵢ.q ≤ (D + 1) ^ (2 * d)`. -/
theorem exists_aux_primes_le {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hε : IsRelSymbol 1 E ε) :
    ∃ 𝔮₁ 𝔮₂ : FinPlace (maximalRealSubfield E), ε 𝔮₁.asIdeal ≠ 0 ∧ ε 𝔮₂.asIdeal ≠ 0 ∧
      (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∉ 𝔮₁.asIdeal ∨
        (r : 𝓞 (maximalRealSubfield E)) ∉ 𝔮₂.asIdeal) ∧
      𝔮₁.q ≤ ((discr E).natAbs + 1) ^ (2 * Module.finrank ℚ (maximalRealSubfield E)) ∧
      𝔮₂.q ≤ ((discr E).natAbs + 1) ^ (2 * Module.finrank ℚ (maximalRealSubfield E)) := by
  set d := Module.finrank ℚ (maximalRealSubfield E)
  set D := (discr E).natAbs
  have hD : D ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero E)
  obtain ⟨p₁, hp₁, hp₁D⟩ := Nat.exists_prime_and_dvd (n := D + 1) (by omega)
  obtain ⟨p₂, hp₂, hp₂D⟩ := Nat.exists_prime_and_dvd (n := D * p₁ + 1)
    (by have := Nat.mul_ne_zero hD hp₁.ne_zero; omega)
  have h₁D : ¬p₁ ∣ D := fun h ↦ hp₁.not_dvd_one ((Nat.dvd_add_right h).1 hp₁D)
  have h₂D : ¬p₂ ∣ D := fun h ↦ hp₂.not_dvd_one ((Nat.dvd_add_right (h.mul_right p₁)).1 hp₂D)
  have h_ne : p₂ ≠ p₁ := fun h ↦ hp₂.not_dvd_one ((Nat.dvd_add_right (h ▸ dvd_mul_left p₁ D)).1 hp₂D)
  have hp₁_le : p₁ ≤ D + 1 := Nat.le_of_dvd (by omega) hp₁D
  have hp₂_le : p₂ ≤ (D + 1) ^ 2 := by
    have h1 : p₂ ≤ D * p₁ + 1 := Nat.le_of_dvd (by omega) hp₂D
    have h2 : D * p₁ ≤ D * (D + 1) := Nat.mul_le_mul_left D hp₁_le
    nlinarith
  obtain ⟨𝔮₁, h𝔮₁, hq₁⟩ := exists_finPlace_natCast_mem (F := maximalRealSubfield E) hp₁
  obtain ⟨𝔮₂, h𝔮₂, hq₂⟩ := exists_finPlace_natCast_mem (F := maximalRealSubfield E) hp₂
  refine ⟨𝔮₁, 𝔮₂, hε.apply_ne_zero_of_not_dvd_discr hp₁ h₁D 𝔮₁ h𝔮₁,
    hε.apply_ne_zero_of_not_dvd_discr hp₂ h₂D 𝔮₂ h𝔮₂, fun r hr ↦ ?_, ?_, ?_⟩
  · by_contra h
    rw [not_or, not_not, not_not] at h
    exact h_ne ((eq_of_natCast_mem_of_natCast_mem hp₂ hr 𝔮₂ h𝔮₂ h.2).symm.trans
      (eq_of_natCast_mem_of_natCast_mem hp₁ hr 𝔮₁ h𝔮₁ h.1))
  · calc 𝔮₁.q ≤ p₁ ^ d := hq₁
      _ ≤ (D + 1) ^ d := Nat.pow_le_pow_left hp₁_le _
      _ ≤ (D + 1) ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
  · calc 𝔮₂.q ≤ p₂ ^ d := hq₂
      _ ≤ ((D + 1) ^ 2) ^ d := Nat.pow_le_pow_left hp₂_le _
      _ = (D + 1) ^ (2 * d) := (pow_mul _ _ _).symm

/-- **Sharpened size bound for `oddClassInt` (M2 Reduction 1 — no `(d + 1)!` factor!):**
`oddClassInt 𝔮₁.q 𝔮₂.q e R L ≤ ((D + 1) ^ (8 * d) * D) ^ (e + 1) * B_L` whenever `|L| ≤ B_L` and
`𝔮₁, 𝔮₂` come from `exists_aux_primes_le`. -/
theorem oddClassInt_le_of_aux_primes {e : ℕ} {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hε : IsRelSymbol 1 E ε) (he : e ≠ 0)
    (hDR : ∀ (ℓ : ℕ) [New.ThePrime ℓ], DeligneRibetStatement ℓ E 0 e 0)
    (h_sym : ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∃ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ,
      IsRelSymbol ℓ E η ∧
      (∃ T : Finset (Ideal (𝓞 (maximalRealSubfield E))), (∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) ∧
        ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
          ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0))) ∧
      (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, IsDirichletValue (classCoeff ℓ η 0 p) 0 z) ∧
      (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, IsDirichletValue (classCoeff ℓ η 0 p) (-(e : ℂ)) z))
    {T₁ : Finset (Ideal (𝓞 (maximalRealSubfield E)))} (hT₁ : ∀ P ∈ T₁, P.IsPrime ∧ P ≠ ⊥)
    (hT₁_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T₁ ↔
      (Odd e ∧ ε v.asIdeal = 0))
    {L : ℚ} (hL0 : L ≠ 0)
    (hL : IsDirichletValue (fun I ↦ ((relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) (L : ℂ))
    {B_L : ℝ} (hL_le : |(L : ℝ)| ≤ B_L)
    (𝔮₁ 𝔮₂ : FinPlace (maximalRealSubfield E)) (h𝔮₁ : ε 𝔮₁.asIdeal ≠ 0) (h𝔮₂ : ε 𝔮₂.asIdeal ≠ 0)
    (h_ne : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∉ 𝔮₁.asIdeal ∨
      (r : 𝓞 (maximalRealSubfield E)) ∉ 𝔮₂.asIdeal) :
    (oddClassInt 𝔮₁.q 𝔮₂.q e
        (∏ P ∈ T₁, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) L : ℝ) ≤
      ((𝔮₁.q ^ 2 * 𝔮₂.q ^ 2 * (discr E).natAbs : ℕ) : ℝ) ^ (e + 1) * B_L := by
  have hY := natCast_oddClassInt hε he hDR h_sym hT₁ hT₁_mem hL0 hL 𝔮₁ 𝔮₂ h𝔮₁ h𝔮₂ h_ne
  set R : ℚ := ∏ P ∈ T₁, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) with hR
  have hW (q : ℕ) (hq : 1 < q) :
      |(((q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ)| ≤ (q : ℚ) ^ (2 * (e + 1)) := by
    have h1 : (1 : ℚ) ≤ (q : ℚ) ^ (2 * (e + 1)) := one_le_pow₀ (mod_cast hq.le)
    push_cast
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hR_le : |R| ≤ ((discr E).natAbs : ℚ) ^ (e + 1) := by
    have h_abs_one (P : Ideal (𝓞 (maximalRealSubfield E))) (hP : P ∈ T₁) :
        |(1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e| ≤
          (Ideal.absNorm P : ℚ) ^ (e + 1) := by
      let v : FinPlace (maximalRealSubfield E) := ⟨P, (hT₁ P hP).1, (hT₁ P hP).2⟩
      have h_odd : ¬Even e := Nat.not_even_iff_odd.2 ((hT₁_mem v).1 hP).1
      have hN : (2 : ℚ) ≤ Ideal.absNorm P := mod_cast v.one_lt_q
      have h1 : (1 : ℚ) ≤ (Ideal.absNorm P : ℚ) ^ e := one_le_pow₀ (by linarith)
      simp only [relChar, h_odd, ↓reduceIte, Int.cast_one, one_mul]
      rw [abs_of_nonpos (by linarith), neg_sub, pow_succ]
      nlinarith
    have h_prod_dvd : ∏ P ∈ T₁, Ideal.absNorm P ∣ (discr E).natAbs := by
      -- Each `P ∈ T₁` has a ramified prime `w` of `E` above it with `w.q = P.absNorm` and
      -- `w.asIdeal ∣ differentIdeal (𝓞 E⁺) (𝓞 E)`; distinct `P` give distinct `w`.
      have h_ex (P : Ideal (𝓞 (maximalRealSubfield E))) (hP : P ∈ T₁) :
          ∃ w : FinPlace E, w.below (maximalRealSubfield E) = ⟨P, (hT₁ P hP).1, (hT₁ P hP).2⟩ ∧
            w.q = Ideal.absNorm P ∧ w.asIdeal ∣ differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) := by
        let v : FinPlace (maximalRealSubfield E) := ⟨P, (hT₁ P hP).1, (hT₁ P hP).2⟩
        obtain ⟨w, hw, hs, hq⟩ := hε.exists_ramified_of_apply_eq_zero v ((hT₁_mem v).1 hP).2
        exact ⟨w, hw, hq, asIdeal_dvd_differentIdeal_of_star_eq_of_q_eq hs (by rw [hw]; exact hq)⟩
      choose w hw_below hw_q hw_dvd using h_ex
      have h_diff_ne : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) ≠ ⊥ := by
        intro hbot
        have h_eq := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
          (maximalRealSubfield E) (𝓞 (maximalRealSubfield E)) E (𝓞 E)
        rw [hbot, Ideal.absNorm_bot, zero_mul] at h_eq
        exact Int.natAbs_ne_zero.2 (discr_ne_zero E) h_eq
      have h_inj : ∀ P₁ (h₁ : P₁ ∈ T₁) P₂ (h₂ : P₂ ∈ T₁),
          (w P₁ h₁).asIdeal = (w P₂ h₂).asIdeal → P₁ = P₂ := by
        intro P₁ h₁ P₂ h₂ h_eq
        have hw_eq : w P₁ h₁ = w P₂ h₂ := IsDedekindDomain.HeightOneSpectrum.ext h_eq
        have hb := congrArg (fun u : FinPlace E ↦ (u.below (maximalRealSubfield E)).asIdeal) hw_eq
        simpa [hw_below P₁ h₁, hw_below P₂ h₂] using hb
      have h_prod_ideal : (∏ P ∈ T₁.attach, (w P.1 P.2).asIdeal) ∣
          differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) := by
        refine Finset.prod_dvd_of_coprime ?_ fun P _ ↦ hw_dvd P.1 P.2
        intro P₁ _ P₂ _ hne
        have h_ne_ideal : (w P₁.1 P₁.2).asIdeal ≠ (w P₂.1 P₂.2).asIdeal := fun h ↦
          hne (Subtype.ext (h_inj P₁.1 P₁.2 P₂.1 P₂.2 h))
        exact Ideal.isCoprime_iff_sup_eq.2
          ((w P₁.1 P₁.2).isMaximal.coprime_of_ne (w P₂.1 P₂.2).isMaximal h_ne_ideal)
      have h_norm_dvd : ∏ P ∈ T₁.attach, Ideal.absNorm (w P.1 P.2).asIdeal ∣
          Ideal.absNorm (differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E)) := by
        rw [← map_prod]
        exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h_prod_ideal)
      have h_eq_prod : ∏ P ∈ T₁, Ideal.absNorm P = ∏ P ∈ T₁.attach, Ideal.absNorm (w P.1 P.2).asIdeal := by
        rw [← Finset.prod_attach T₁ Ideal.absNorm]
        exact Finset.prod_congr rfl fun P _ ↦ (hw_q P.1 P.2).symm
      rw [h_eq_prod, natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        (maximalRealSubfield E) (𝓞 (maximalRealSubfield E)) E (𝓞 E)]
      exact h_norm_dvd.mul_right _
    have hD_pos : 0 < (discr E).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (discr_ne_zero E))
    have h_prod_le : (∏ P ∈ T₁, Ideal.absNorm P : ℕ) ≤ (discr E).natAbs :=
      Nat.le_of_dvd hD_pos h_prod_dvd
    calc |R| = ∏ P ∈ T₁, |(1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e| :=
          Finset.abs_prod ..
      _ ≤ ∏ P ∈ T₁, (Ideal.absNorm P : ℚ) ^ (e + 1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) h_abs_one
      _ = ((∏ P ∈ T₁, Ideal.absNorm P : ℕ) : ℚ) ^ (e + 1) := by
          rw [Finset.prod_pow]; push_cast; rfl
      _ ≤ ((discr E).natAbs : ℚ) ^ (e + 1) := by gcongr
  have hY_real : (oddClassInt 𝔮₁.q 𝔮₂.q e R L : ℝ) =
      |((((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) : ℝ)| *
        |((((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) : ℝ)| * |(R : ℝ)| * |(L : ℝ)| := by
    have h1 : ((oddClassInt 𝔮₁.q 𝔮₂.q e R L : ℕ) : ℝ) =
        ((|(((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) *
            (((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) * R * L| : ℚ) : ℝ) := by
      exact_mod_cast hY
    simpa [Rat.cast_abs, abs_mul] using h1
  have hW₁_r : |((((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) : ℝ)| ≤ (𝔮₁.q : ℝ) ^ (2 * (e + 1)) := by
    exact_mod_cast hW 𝔮₁.q 𝔮₁.one_lt_q
  have hW₂_r : |((((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) : ℝ)| ≤ (𝔮₂.q : ℝ) ^ (2 * (e + 1)) := by
    exact_mod_cast hW 𝔮₂.q 𝔮₂.one_lt_q
  have hR_r : |(R : ℝ)| ≤ ((discr E).natAbs : ℝ) ^ (e + 1) := by exact_mod_cast hR_le
  calc (oddClassInt 𝔮₁.q 𝔮₂.q e R L : ℝ)
      = |((((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) : ℝ)| *
          |((((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) : ℝ)| * |(R : ℝ)| * |(L : ℝ)| := hY_real
    _ ≤ (𝔮₁.q : ℝ) ^ (2 * (e + 1)) * (𝔮₂.q : ℝ) ^ (2 * (e + 1)) *
          ((discr E).natAbs : ℝ) ^ (e + 1) * B_L := by
        gcongr
    _ = ((𝔮₁.q ^ 2 * 𝔮₂.q ^ 2 * (discr E).natAbs : ℕ) : ℝ) ^ (e + 1) * B_L := by
        push_cast
        simp only [pow_mul, mul_pow]

/-- A prime `w` of `E` over `v = w.below E⁺` has `w.q = v.q` or `w.q = v.q ^ 2`. -/
lemma finPlace_q_eq_or_sq (w : FinPlace E) :
    w.q = (w.below (maximalRealSubfield E)).q ∨ w.q = (w.below (maximalRealSubfield E)).q ^ 2 := by
  classical
  let v : FinPlace (maximalRealSubfield E) := w.below (maximalRealSubfield E)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have h_main := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E)
    (E ≃ₐ[maximalRealSubfield E] E)
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (E ≃ₐ[maximalRealSubfield E] E),
    IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two] at h_main
  have hf_dvd : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E)) ∣ 2 :=
    ⟨(v.asIdeal.primesOver (𝓞 E)).ncard * v.asIdeal.ramificationIdxIn (𝓞 E), by rw [← h_main]; ring⟩
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E)) :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at h_main; omega
  have hf_le : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E)) ≤ 2 := Nat.le_of_dvd (by norm_num) hf_dvd
  have h_pow : v.q ^ w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E)) = w.q :=
    v.asIdeal.absNorm_pow_inertiaDeg w.asIdeal
  rcases (show w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E)) = 1 ∨
      w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E)) = 2 by omega) with hf1 | hf2
  · left; simpa [hf1] using h_pow.symm
  · right; simpa [hf2] using h_pow.symm

/-- For any prime `𝔮` of `E⁺` not dividing `ℓ`, a Frobenius element `g₁ ∈ Gal(Ω/E)` at a prime
`w` of `E` above `𝔮` yields `μ ≤ v_ℓ(𝔮.q ^ (2 * (e + 1)) - 1)` with
`ℓ ^ (μ + 1) ∤ 1 - cyc(g₁) ^ (e + 1)`. -/
private lemma exists_frob_mu_le_padicValInt [Algebra E New.Ω] {ℓ e : ℕ} [New.ThePrime ℓ]
    (𝔮 : FinPlace (maximalRealSubfield E)) (h𝔮l : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) :
    ∃ (g₁ : Gal(New.Ω / E)) (μ : ℕ),
      ¬(ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ 1 - ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (e + 1) ∧
      μ ≤ padicValInt ℓ ((𝔮.q : ℤ) ^ (2 * (e + 1)) - 1) := by
  have h_prime : ℓ.Prime := Fact.out
  obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield E) E) 𝔮
  change w.below (maximalRealSubfield E) = 𝔮 at hw
  have hA : New.IsPlaceOver (New.placeOver w) w := w.isPlaceOver_placeOver
  have hAv : New.IsPlaceOver (New.placeOver w) 𝔮 := hw ▸ hA.isPlaceOver_below
  obtain ⟨g₁, hg₁_frob⟩ := hA.exists_isFrob Gal(New.Ω / E)
  have hAl : (New.placeOver w).valuation (ℓ : New.Ω) = 1 :=
    hAv.valuation_natCast_eq_one_iff.2 h𝔮l
  have h_cyc : ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (w.q : ℤ_[ℓ]) :=
    hg₁_frob.cyclotomicChar_eq ℓ hAl
  have hw_ne : (1 : ℤ) - (w.q : ℤ) ^ (e + 1) ≠ 0 := by
    have h1 : (1 : ℤ) < (w.q : ℤ) := mod_cast w.one_lt_q
    have h2 : (1 : ℤ) < (w.q : ℤ) ^ (e + 1) := one_lt_pow₀ h1 (Nat.succ_ne_zero e)
    omega
  have hW_ne : (𝔮.q : ℤ) ^ (2 * (e + 1)) - 1 ≠ 0 := by
    have h1 : (1 : ℤ) < (𝔮.q : ℤ) := mod_cast 𝔮.one_lt_q
    have h2 : (1 : ℤ) < (𝔮.q : ℤ) ^ (2 * (e + 1)) := one_lt_pow₀ h1 (by omega)
    omega
  have h_dvd_W : (1 : ℤ) - (w.q : ℤ) ^ (e + 1) ∣ (𝔮.q : ℤ) ^ (2 * (e + 1)) - 1 := by
    rcases finPlace_q_eq_or_sq w with hq1 | hq2
    · rw [hw] at hq1
      refine ⟨-((𝔮.q : ℤ) ^ (e + 1) + 1), ?_⟩
      rw [hq1, show 2 * (e + 1) = (e + 1) + (e + 1) by ring, pow_add]
      ring
    · rw [hw] at hq2
      refine ⟨-1, ?_⟩
      rw [hq2, Nat.cast_pow, ← pow_mul]
      ring
  refine ⟨g₁, padicValInt ℓ ((1 : ℤ) - (w.q : ℤ) ^ (e + 1)), fun h_dvd ↦ ?_, ?_⟩
  · rw [h_cyc] at h_dvd
    have h_int : ((ℓ : ℤ) ^ (padicValInt ℓ ((1 : ℤ) - (w.q : ℤ) ^ (e + 1)) + 1)) ∣
        (1 : ℤ) - (w.q : ℤ) ^ (e + 1) := by
      refine (PadicInt.pow_p_dvd_int_iff (p := ℓ) _ _).1 ?_
      push_cast; exact h_dvd
    rcases (padicValInt_dvd_iff _ _).1 h_int with h0 | h_le
    · exact hw_ne h0
    · omega
  · have h_pow_dvd : ((ℓ : ℤ) ^ padicValInt ℓ ((1 : ℤ) - (w.q : ℤ) ^ (e + 1))) ∣
        (𝔮.q : ℤ) ^ (2 * (e + 1)) - 1 :=
      (padicValInt_dvd _).trans h_dvd_W
    exact ((padicValInt_dvd_iff _ _).1 h_pow_dvd).resolve_left hW_ne

/-- **M2 Reduction 1 assembled integer `Y_e` (ZERO `BrumerStarkStatement`, ZERO `r > [E⁺ : ℚ] + 1`,
ZERO `(d + 1)!`):** for any CM field `E`, any `e ≠ 0`, and any nonzero rational value `L` of
`L(-e, relChar ε e)` satisfying `|L| ≤ B_L` and `DeligneRibetStatement ℓ E 0 e 0` at every prime
`ℓ`, there exists a nonzero integer `Y : ℕ` (built from two unramified primes `𝔮₁, 𝔮₂` over
distinct rational primes `p₁, p₂ ≤ (|disc E| + 1)^2` with no `(d + 1)!`) such that:
1. `Y ≤ (((|disc E| + 1) ^ (8 * [E⁺ : ℚ]) * |disc E|) : ℝ) ^ (e + 1) * B_L`
   (giving `log Y ≤ (e + 1) * (8 d + 1) * log (|disc E| + 1) + log B_L`, polynomial of degree `3`
   in `[E : ℚ] + e + log |disc E| + 2` whenever `log B_L` is cubic);
2. at every prime `ℓ`, there exist `g₁ ∈ Gal(Ω/E)` and `μ : ℕ` with `ℓ^(μ+1) ∤ 1 - cyc(g₁)^(e+1)`
   and `μ + padicValRat ℓ (Eu T * L) ≤ padicValRat ℓ (Y : ℚ)` (directly feeding BOTH dyadic `(BS₂)`
   annihilation and odd-prime `(SBS_odd)` Fitting-ideal length bounds with zero extra factors!). -/
theorem exists_oddClassInt_of_deligneRibet [Algebra E New.Ω] {e : ℕ}
    {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hε : IsRelSymbol 1 E ε) (he : e ≠ 0)
    (hDR : ∀ (ℓ : ℕ) [New.ThePrime ℓ], DeligneRibetStatement ℓ E 0 e 0)
    (h_sym : ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∃ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ,
      IsRelSymbol ℓ E η ∧
      (∃ T : Finset (Ideal (𝓞 (maximalRealSubfield E))), (∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) ∧
        ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
          ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0))) ∧
      (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, IsDirichletValue (classCoeff ℓ η 0 p) 0 z) ∧
      (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, IsDirichletValue (classCoeff ℓ η 0 p) (-(e : ℂ)) z))
    {T₁ : Finset (Ideal (𝓞 (maximalRealSubfield E)))} (hT₁ : ∀ P ∈ T₁, P.IsPrime ∧ P ≠ ⊥)
    (hT₁_mem : ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T₁ ↔
      (Odd e ∧ ε v.asIdeal = 0))
    {L : ℚ} (hL0 : L ≠ 0)
    (hL : IsDirichletValue (fun I ↦ ((relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) (L : ℂ))
    {B_L : ℝ} (hB_L : 0 ≤ B_L) (hL_le : |(L : ℝ)| ≤ B_L) :
    ∃ Y : ℕ, Y ≠ 0 ∧
      (Y : ℝ) ≤
        ((((discr E).natAbs + 1) ^ (8 * Module.finrank ℚ (maximalRealSubfield E)) *
          (discr E).natAbs : ℕ) : ℝ) ^ (e + 1) * B_L ∧
      ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∃ (g₁ : Gal(New.Ω / E)) (μ : ℕ),
        ¬(ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ 1 - ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (e + 1) ∧
        ∀ {T : Finset (Ideal (𝓞 (maximalRealSubfield E)))},
          (∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) →
          (∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
            ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0))) →
          (μ : ℤ) + padicValRat ℓ ((∏ P ∈ T, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) * L) ≤
            padicValRat ℓ (Y : ℚ) := by
  obtain ⟨𝔮₁, 𝔮₂, h𝔮₁, h𝔮₂, h_ne, hq₁_le, hq₂_le⟩ := exists_aux_primes_le hε
  set R : ℚ := ∏ P ∈ T₁, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)
  set Y : ℕ := oddClassInt 𝔮₁.q 𝔮₂.q e R L
  have hY_eq := natCast_oddClassInt hε he hDR h_sym hT₁ hT₁_mem hL0 hL 𝔮₁ 𝔮₂ h𝔮₁ h𝔮₂ h_ne
  have hR0 : R ≠ 0 := prod_relEuler_ne_zero hε he hT₁
  have hW_ne (𝔮 : FinPlace (maximalRealSubfield E)) : (𝔮.q : ℤ) ^ (2 * (e + 1)) - 1 ≠ 0 := by
    have h1 : (1 : ℤ) < (𝔮.q : ℤ) ^ (2 * (e + 1)) :=
      one_lt_pow₀ (mod_cast 𝔮.one_lt_q) (by omega)
    omega
  have hW₁0 : (((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (hW_ne 𝔮₁)
  have hW₂0 : (((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (hW_ne 𝔮₂)
  have hY_ne : Y ≠ 0 := by
    intro h0
    have hq0 : ((Y : ℕ) : ℚ) = 0 := by simp [h0]
    rw [hq0] at hY_eq
    have h_abs0 := abs_eq_zero.1 hY_eq.symm
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hW₁0 hW₂0) hR0) hL0 h_abs0
  refine ⟨Y, hY_ne, ?_, fun ℓ _ ↦ ?_⟩
  · have h_le := oddClassInt_le_of_aux_primes hε he hDR h_sym hT₁ hT₁_mem hL0 hL hL_le
      𝔮₁ 𝔮₂ h𝔮₁ h𝔮₂ h_ne
    have h_prod_le : 𝔮₁.q ^ 2 * 𝔮₂.q ^ 2 * (discr E).natAbs ≤
        ((discr E).natAbs + 1) ^ (8 * Module.finrank ℚ (maximalRealSubfield E)) *
          (discr E).natAbs := by
      set d := Module.finrank ℚ (maximalRealSubfield E)
      set D := (discr E).natAbs
      have h1 : 𝔮₁.q ^ 2 ≤ (D + 1) ^ (4 * d) := by
        calc 𝔮₁.q ^ 2 ≤ ((D + 1) ^ (2 * d)) ^ 2 := Nat.pow_le_pow_left hq₁_le 2
          _ = (D + 1) ^ (4 * d) := by rw [← pow_mul]; ring_nf
      have h2 : 𝔮₂.q ^ 2 ≤ (D + 1) ^ (4 * d) := by
        calc 𝔮₂.q ^ 2 ≤ ((D + 1) ^ (2 * d)) ^ 2 := Nat.pow_le_pow_left hq₂_le 2
          _ = (D + 1) ^ (4 * d) := by rw [← pow_mul]; ring_nf
      have h12 : 𝔮₁.q ^ 2 * 𝔮₂.q ^ 2 ≤ (D + 1) ^ (8 * d) := by
        calc 𝔮₁.q ^ 2 * 𝔮₂.q ^ 2 ≤ (D + 1) ^ (4 * d) * (D + 1) ^ (4 * d) :=
              Nat.mul_le_mul h1 h2
          _ = (D + 1) ^ (8 * d) := by rw [← pow_add]; ring_nf
      exact Nat.mul_le_mul_right D h12
    calc (Y : ℝ) ≤ ((𝔮₁.q ^ 2 * 𝔮₂.q ^ 2 * (discr E).natAbs : ℕ) : ℝ) ^ (e + 1) * B_L := h_le
      _ ≤ ((((discr E).natAbs + 1) ^ (8 * Module.finrank ℚ (maximalRealSubfield E)) *
            (discr E).natAbs : ℕ) : ℝ) ^ (e + 1) * B_L := by
          gcongr
  · have h_val_Y : padicValRat ℓ (Y : ℚ) =
        (padicValInt ℓ ((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1) : ℤ) +
          (padicValInt ℓ ((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1) : ℤ) +
          padicValRat ℓ R + padicValRat ℓ L := by
      have h_abs : padicValRat ℓ (Y : ℚ) =
          padicValRat ℓ ((((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) *
            (((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) * R * L) := by
        rw [show (Y : ℚ) = |(((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) *
            (((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) * R * L| from hY_eq]
        rcases abs_cases ((((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) *
            (((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1 : ℤ) : ℚ) * R * L) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
        · rw [h, padicValRat.neg]
      rw [h_abs, padicValRat.mul (mul_ne_zero (mul_ne_zero hW₁0 hW₂0) hR0) hL0,
        padicValRat.mul (mul_ne_zero hW₁0 hW₂0) hR0, padicValRat.mul hW₁0 hW₂0,
        padicValRat.of_int, padicValRat.of_int]
    rcases h_ne ℓ Fact.out with h1 | h2
    · obtain ⟨g₁, μ, hμ, hμ_le⟩ := exists_frob_mu_le_padicValInt (E := E) (ℓ := ℓ) (e := e) 𝔮₁ h1
      refine ⟨g₁, μ, hμ, fun {T} hT hT_mem ↦ ?_⟩
      have hEuT0 : ∏ P ∈ T, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) ≠ 0 :=
        prod_relEuler_ne_zero hε he hT
      rw [padicValRat.mul hEuT0 hL0,
        padicValRat_prod_relEuler_eq hε he hT hT_mem hT₁ hT₁_mem, h_val_Y]
      have hμ' : (μ : ℤ) ≤ padicValInt ℓ ((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1) := mod_cast hμ_le
      have h_nn : (0 : ℤ) ≤ padicValInt ℓ ((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1) := Int.natCast_nonneg _
      linarith
    · obtain ⟨g₁, μ, hμ, hμ_le⟩ := exists_frob_mu_le_padicValInt (E := E) (ℓ := ℓ) (e := e) 𝔮₂ h2
      refine ⟨g₁, μ, hμ, fun {T} hT hT_mem ↦ ?_⟩
      have hEuT0 : ∏ P ∈ T, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) ≠ 0 :=
        prod_relEuler_ne_zero hε he hT
      rw [padicValRat.mul hEuT0 hL0,
        padicValRat_prod_relEuler_eq hε he hT hT_mem hT₁ hT₁_mem, h_val_Y]
      have hμ' : (μ : ℤ) ≤ padicValInt ℓ ((𝔮₂.q : ℤ) ^ (2 * (e + 1)) - 1) := mod_cast hμ_le
      have h_nn : (0 : ℤ) ≤ padicValInt ℓ ((𝔮₁.q : ℤ) ^ (2 * (e + 1)) - 1) := Int.natCast_nonneg _
      linarith

/-! ## M2 Wave 2A: Layer classes, Chebotarev smoothing primes, and odd-prime Strong Brumer–Stark -/

section OddPrimeSBS

open Module Polynomial IsDiscreteValuationRing Selmer
open scoped Pointwise

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

/-- The class in `(ℤ/ℓ^b)ˣ × {±1}` of `g` (`ε = false`) or `c · g` (`ε = true`), for `g ∈ Gal(Ω/E)`
and complex conjugation `c`. -/
def layerClass (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [Algebra E New.Ω]
    (b : ℕ) (g : Gal(New.Ω / E)) (ε : Bool) : (ZMod (ℓ ^ b))ˣ × ℤˣ :=
  (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g * (bif ε then -1 else 1),
    bif ε then -1 else 1)

omit [NumberField E] [IsCMField E] in
lemma layerClass_mul {ℓ : ℕ} [New.ThePrime ℓ] {b : ℕ} (g g' : Gal(New.Ω / E)) (ε ε' : Bool) :
    layerClass ℓ E b (g * g') (xor ε ε') = layerClass ℓ E b g ε * layerClass ℓ E b g' ε' := by
  cases ε <;> cases ε' <;> simp [layerClass, mul_comm]

omit [NumberField E] [IsCMField E] in
lemma layerClass_one {ℓ : ℕ} [New.ThePrime ℓ] {b : ℕ} : layerClass ℓ E b 1 false = 1 := by
  simp [layerClass]

omit [NumberField E] [IsCMField E] in
lemma layerClass_eq_iff {ℓ : ℕ} [New.ThePrime ℓ] {b : ℕ} {g g' : Gal(New.Ω / E)} {ε ε' : Bool} :
    layerClass ℓ E b g ε = layerClass ℓ E b g' ε' ↔
      ε = ε' ∧ g⁻¹ * g' ∈ New.OddPart.layerKer ℓ E b := by
  have h_ne : (1 : ℤˣ) ≠ -1 := by decide
  have h_ker : g⁻¹ * g' ∈ New.OddPart.layerKer ℓ E b ↔
      New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g =
        New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g' := by
    rw [New.OddPart.layerKer, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  rw [h_ker]
  cases ε <;> cases ε' <;> simp [layerClass, h_ne, h_ne.symm]

omit [NumberField E] [IsCMField E] in
lemma exists_gal_eq_of_fix (f : New.Ω ≃+* New.Ω)
    (hf : ∀ x : E, f (algebraMap E New.Ω x) = algebraMap E New.Ω x) :
    ∃ g : Gal(New.Ω / E), ∀ x : New.Ω, g x = f x :=
  ⟨{ f with commutes' := hf }, fun _ ↦ rfl⟩

/-- If `q = N(v)` and `σ` is a Frobenius element for `q` at a place `A` over `w`, then `w.q ≤ q`. -/
private lemma q_le_of_isFrob_gal {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {Γ : Type*} [Group Γ] [MulSemiringAction Γ New.Ω]
    {A : New.ClosurePlace} {v : FinPlace F} (hA : New.IsPlaceOver A v) {q : ℕ} (hq : 1 < q)
    {σ : Γ} (hσ_fix : ∀ x : F, σ • algebraMap F New.Ω x = algebraMap F New.Ω x)
    (hσ : New.IsFrob A q σ) : v.q ≤ q := by
  classical
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have h_card : Fintype.card (𝓞 F ⧸ v.asIdeal) = v.q := by
    rw [← Nat.card_eq_fintype_card, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have h_pow (x : 𝓞 F ⧸ v.asIdeal) : x ^ q = x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have h_mem : (a : F) - (a : F) ^ q = ((a - a ^ q : 𝓞 F) : F) := by push_cast; rfl
    rw [← hA (a - a ^ q)]
    have h_frob := hσ.2 (algebraMap F New.Ω (a : F))
      (A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A a⟩)
    have h_fix : σ • algebraMap F New.Ω (a : F) = algebraMap F New.Ω (a : F) := hσ_fix (a : F)
    rw [h_fix, ← map_pow, ← map_sub, h_mem] at h_frob
    exact h_frob
  have h_roots : ∀ x : 𝓞 F ⧸ v.asIdeal,
      Polynomial.IsRoot (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ v.asIdeal)) x :=
    fun x ↦ by simp [Polynomial.IsRoot, h_pow x]
  have h_poly_ne : (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ v.asIdeal)) ≠ 0 := by
    intro h0
    have h_coeff := congrArg (fun p : Polynomial (𝓞 F ⧸ v.asIdeal) ↦ p.coeff q) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_zero,
      ↓reduceIte, hq.ne, sub_zero] at h_coeff
    exact one_ne_zero h_coeff
  have h_sub : (Finset.univ : Finset (𝓞 F ⧸ v.asIdeal)).val ⊆
      (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ v.asIdeal)).roots :=
    fun x _ ↦ (Polynomial.mem_roots h_poly_ne).2 (h_roots x)
  have h_le_card : Fintype.card (𝓞 F ⧸ v.asIdeal) ≤
      (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ v.asIdeal)).roots.card := by
    have h1 := Multiset.card_le_card (Multiset.le_iff_subset Finset.univ.nodup |>.2 h_sub)
    simpa using h1
  have h_deg : (Polynomial.X ^ q - Polynomial.X : Polynomial (𝓞 F ⧸ v.asIdeal)).natDegree ≤ q :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le q)
      (Polynomial.natDegree_X_le.trans hq.le))
  rw [← h_card]
  exact h_le_card.trans ((Polynomial.card_roots' _).trans h_deg)

/-- A Frobenius element of `Gal(Ω/E⁺)` that fixes `E` gives the class of a split prime. -/
lemma exists_layerClass_eq_of_isFrob_of_fix {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) (b : ℕ) (w : FinPlace E)
    (hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ (w.below (maximalRealSubfield E)).asIdeal)
    (hv : η (w.below (maximalRealSubfield E)).asIdeal ≠ 0)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A w) {τ : Gal(New.Ω / maximalRealSubfield E)}
    (hτ : New.IsFrob A (w.below (maximalRealSubfield E)).q τ)
    (h_fix : ∀ x : E, τ (algebraMap E New.Ω x) = algebraMap E New.Ω x) :
    ∃ (g : Gal(New.Ω / E)) (ε : Bool),
      (((layerClass ℓ E b g ε).1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) =
        ((w.below (maximalRealSubfield E)).q : ZMod (ℓ ^ b)) ∧
      (((layerClass ℓ E b g ε).2 : ℤˣ) : ℤ) = η (w.below (maximalRealSubfield E)).asIdeal := by
  have hAv : New.IsPlaceOver A (w.below (maximalRealSubfield E)) := hA.isPlaceOver_below
  have hN : A ((ℓ ^ b : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hAv.valuation_natCast_eq_one_iff.2 hl, one_pow]
  obtain ⟨g, hg⟩ : ∃ g : Gal(New.Ω / E), ∀ x : New.Ω, g x = (τ : New.Ω ≃+* New.Ω) x :=
    exists_gal_eq_of_fix (τ : New.Ω ≃+* New.Ω) h_fix
  have hg' (x : New.Ω) : g • x = τ • x := hg x
  have hg_frob : New.IsFrob A (w.below (maximalRealSubfield E)).q g := by
    refine ⟨New.mem_decompGroup_iff.2 fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hg']; exact New.mem_decompGroup_iff.1 hτ.1 x
    · rw [hg']; exact hτ.2 x hx
  have hq : w.q = (w.below (maximalRealSubfield E)).q := by
    refine le_antisymm ?_ ?_
    · exact q_le_of_isFrob_gal hA (w.below (maximalRealSubfield E)).one_lt_q
        (fun x ↦ g.commutes x) hg_frob
    · obtain ⟨σ, hσ⟩ : ∃ σ : Gal(New.Ω / E), New.IsFrob A w.q σ := hA.exists_isFrob Gal(New.Ω / E)
      refine q_le_of_isFrob_gal hAv w.one_lt_q (fun x ↦ ?_) hσ
      rw [IsScalarTower.algebraMap_apply (maximalRealSubfield E) E New.Ω]
      exact σ.commutes _
  have h_split : star w ≠ w := fun h_star ↦ hv (hη.apply_of_ramified w h_star hq)
  refine ⟨g, false, ?_, ?_⟩
  · simpa [layerClass] using hg_frob.cyclotomicCharMod_eq hN
  · simp [layerClass, hη.apply_of_split w hl h_split]

/-- The class of a prime of `E⁺` not dividing `ℓ` and unramified in `E` is the class of an element
of `Gal(Ω/E⁺)`. -/
theorem exists_layerClass_eq_of_prime {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) (b : ℕ)
    (v : FinPlace (maximalRealSubfield E)) (hv : η v.asIdeal ≠ 0) :
    ∃ (g : Gal(New.Ω / E)) (ε : Bool),
      (((layerClass ℓ E b g ε).1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (v.q : ZMod (ℓ ^ b)) ∧
      (((layerClass ℓ E b g ε).2 : ℤˣ) : ℤ) = η v.asIdeal := by
  classical
  have hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal := fun h ↦ hv (hη.apply_of_dvd v h)
  obtain ⟨w, rfl⟩ : ∃ w : FinPlace E, w.below (maximalRealSubfield E) = v :=
    FinPlace.comap_surjective _ v
  have hA : New.IsPlaceOver (New.placeOver w) w := w.isPlaceOver_placeOver
  have hAv : New.IsPlaceOver (New.placeOver w) (w.below (maximalRealSubfield E)) :=
    hA.isPlaceOver_below
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(New.Ω / maximalRealSubfield E),
      New.IsFrob (New.placeOver w) (w.below (maximalRealSubfield E)).q τ :=
    hAv.exists_isFrob Gal(New.Ω / maximalRealSubfield E)
  have h_res (x : E) : τ (algebraMap E New.Ω x) = algebraMap E New.Ω (τ.restrictNormal E x) :=
    (τ.restrictNormal_commutes E x).symm
  have h_mem : τ.restrictNormal E ∈
      ({1, IsCMField.complexConj E} : Finset (E ≃ₐ[maximalRealSubfield E] E)) :=
    New.pair_complexConj_eq_univ (E := E) ▸ Finset.mem_univ _
  rw [Finset.mem_insert, Finset.mem_singleton] at h_mem
  rcases h_mem with h_one | h_conj
  · exact exists_layerClass_eq_of_isFrob_of_fix hη b w hl hv hA hτ fun x ↦ by
      rw [h_res, h_one, AlgEquiv.one_apply]
  · have h_star (x : E) : τ (algebraMap E New.Ω x) = algebraMap E New.Ω (star x) := by
      rw [h_res, h_conj, New.complexConj_apply_eq_star]
    have hN : (New.placeOver w) ((ℓ ^ b : ℕ) : New.Ω) = 1 := by
      rw [Nat.cast_pow, map_pow, hAv.valuation_natCast_eq_one_iff.2 hl, one_pow]
    have h_stab : τ • New.placeOver w = New.placeOver w := MulAction.mem_stabilizer_iff.1 hτ.1
    have hw_star : star w = w := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
      rw [New.mem_star_place, ← hA (star x), ← hA x]
      have h1 := New.smul_apply_smul_lt_one_iff (A := New.placeOver w) τ
        (x := algebraMap E New.Ω (x : E))
      rw [h_stab] at h1
      have h2 : τ • algebraMap E New.Ω (x : E) = algebraMap E New.Ω ((star x : 𝓞 E) : E) :=
        h_star x
      rw [h2] at h1
      exact h1
    have hq : w.q ≠ (w.below (maximalRealSubfield E)).q := fun hq ↦
      hv (hη.apply_of_ramified w hw_star hq)
    have hη_val : η (w.below (maximalRealSubfield E)).asIdeal = -1 :=
      hη.apply_of_inert w hl hw_star hq
    obtain ⟨g, hg⟩ : ∃ g : Gal(New.Ω / E), ∀ x : New.Ω,
        g x = ((New.cmConj : New.Ω ≃+* New.Ω) * (τ : New.Ω ≃+* New.Ω)) x :=
      exists_gal_eq_of_fix _ fun x ↦ by
        change New.cmConj (τ (algebraMap E New.Ω x)) = algebraMap E New.Ω x
        rw [h_star, New.cmConj_algebraMap, star_star]
    have h_char : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g =
        New.cyclotomicCharMod (Γ := Gal(New.Ω / ℚ)) New.Ω (ℓ ^ b) New.cmConj *
          New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ b) τ := by
      simp only [New.cyclotomicCharMod, MonoidHom.comp_apply]
      rw [← map_mul]
      congr 1
      exact RingEquiv.ext hg
    have h_frob :
        ((New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ b) τ :
          (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = ((w.below (maximalRealSubfield E)).q : ZMod (ℓ ^ b)) :=
      hτ.cyclotomicCharMod_eq hN
    refine ⟨g, true, ?_, ?_⟩
    · simp [layerClass, h_char, New.isComplexConj_cmConj.cyclotomicCharMod_eq_neg_one, h_frob]
    · simp [layerClass, hη_val]

/-- The class of any nonzero ideal of `E⁺` with `η I ≠ 0` is a `layerClass`. -/
theorem exists_layerClass_eq_of_ideal {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) (b : ℕ)
    (I : Ideal (𝓞 (maximalRealSubfield E))) (hI : I ≠ ⊥) (hηI : η I ≠ 0) :
    ∃ (g : Gal(New.Ω / E)) (ε : Bool),
      (((layerClass ℓ E b g ε).1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) =
        (Ideal.absNorm I : ZMod (ℓ ^ b)) ∧
      (((layerClass ℓ E b g ε).2 : ℤˣ) : ℤ) = η I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ J hJ =>
    obtain rfl : J = 1 := isUnit_iff_eq_one.1 hJ
    refine ⟨1, false, ?_, ?_⟩
    · simp only [layerClass_one, Prod.fst_one, Units.val_one, Ideal.one_eq_top, Ideal.absNorm_top,
        Nat.cast_one]
    · simp only [layerClass_one, Prod.snd_one, Units.val_one, map_one]
  | h₃ J P hJ hP ih =>
    have h_mul : η P * η J ≠ 0 := by rwa [← map_mul]
    have hP_bot : P ≠ ⊥ := hP.ne_zero
    have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_bot).1 hP
    obtain ⟨g, ε, hg1, hg2⟩ :=
      exists_layerClass_eq_of_prime hη b ⟨P, hP_prime, hP_bot⟩ (left_ne_zero_of_mul h_mul)
    obtain ⟨g', ε', hg1', hg2'⟩ := ih hJ (right_ne_zero_of_mul h_mul)
    refine ⟨g * g', xor ε ε', ?_, ?_⟩
    · rw [layerClass_mul, Prod.fst_mul, Units.val_mul, hg1, hg1', map_mul, Nat.cast_mul]
    · rw [layerClass_mul, Prod.snd_mul, Units.val_mul, hg2, hg2', map_mul]

lemma theta_eq_zero_of_not_exists_layerClass {ℓ b : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz₀ : ∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z₀ p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ} (hθ : ∀ p, (θ p : ℂ) = z₀ p - (𝔮.q : ℂ) * z₀ (p * q₀⁻¹))
    (p : (ZMod (ℓ ^ b))ˣ × ℤˣ)
    (hp : ¬∃ (x : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b x ε = p) : θ p = 0 := by
  have hq₀_mem : ∃ (g₀ : Gal(New.Ω / E)) (ε₀ : Bool), layerClass ℓ E b g₀ ε₀ = q₀ := by
    have hη𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero _
    obtain ⟨g₀, ε₀, h1, h2⟩ := exists_layerClass_eq_of_prime hη b 𝔮 hη𝔮
    exact ⟨g₀, ε₀, Prod.ext (Units.ext (h1.trans hq₁.symm)) (Units.ext (h2.trans hq₂.symm))⟩
  have h_zero (r : (ZMod (ℓ ^ b))ˣ × ℤˣ)
      (hr : ¬∃ (x : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b x ε = r) : z₀ r = 0 := by
    refine (hz₀ r).unique zero_ne_one ((IsDirichletValue.zero 0).congr fun I hI ↦ ?_)
    symm
    by_contra hc
    have h_cond : η I = ((r.2 : ℤˣ) : ℤ) ∧
        (Ideal.absNorm I : ZMod (ℓ ^ b)) = ((r.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) := by
      by_contra h_not
      exact hc (by simp [classCoeff, h_not])
    have hηI : η I ≠ 0 := by rw [h_cond.1]; exact Units.ne_zero _
    obtain ⟨g, ε, h1, h2⟩ := exists_layerClass_eq_of_ideal hη b I hI hηI
    exact hr ⟨g, ε, Prod.ext (Units.ext (h1.trans h_cond.2)) (Units.ext (h2.trans h_cond.1))⟩
  have hp_shift : ¬∃ (x : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b x ε = p * q₀⁻¹ := by
    rintro ⟨x, ε, hx⟩
    obtain ⟨g₀, ε₀, hg₀⟩ := hq₀_mem
    refine hp ⟨x * g₀, xor ε ε₀, ?_⟩
    rw [layerClass_mul, hx, hg₀, inv_mul_cancel_right]
  have h_eq : (θ p : ℂ) = 0 := by
    rw [hθ p, h_zero p hp, h_zero (p * q₀⁻¹) hp_shift, mul_zero, sub_self]
  exact_mod_cast h_eq

omit [Algebra E New.Ω] in
/-- Only finitely many primes `w` of `E` ramify over `E⁺`. -/
theorem finite_ramified_over_real :
    {w : FinPlace E | star w = w ∧ w.q = (w.below (maximalRealSubfield E)).q}.Finite := by
  have h_diff_ne : differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) ≠ ⊥ := by
    intro hbot
    have h_eq := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      (maximalRealSubfield E) (𝓞 (maximalRealSubfield E)) E (𝓞 E)
    rw [hbot, Ideal.absNorm_bot, zero_mul] at h_eq
    exact Int.natAbs_ne_zero.2 (discr_ne_zero E) h_eq
  have h_fin_factors :
      {P : Ideal (𝓞 E) | P.IsPrime ∧ P ≠ ⊥ ∧ P ∣ differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E)}.Finite := by
    have h_sub : {P : Ideal (𝓞 E) | P.IsPrime ∧ P ≠ ⊥ ∧
        P ∣ differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E)} ⊆
        ((UniqueFactorizationMonoid.normalizedFactors
          (differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E))).toFinset : Set (Ideal (𝓞 E))) := by
      intro P ⟨hP_prime, hP_ne, hP_dvd⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset]
      obtain ⟨Q, hQ_mem, hQ_assoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        h_diff_ne ((Ideal.prime_iff_isPrime hP_ne).2 hP_prime).irreducible hP_dvd
      have hQ_eq : Q = P := by
        obtain ⟨u, hu⟩ := hQ_assoc
        have hu1 : (u : Ideal (𝓞 E)) = 1 := isUnit_iff_eq_one.1 u.isUnit
        rw [← hu, hu1, mul_one]
      rwa [← hQ_eq]
    exact (Finset.finite_toSet _).subset h_sub
  refine (h_fin_factors.preimage
    (fun w₁ _ w₂ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)).subset fun w hw ↦ ?_
  exact ⟨w.isPrime, w.ne_bot, asIdeal_dvd_differentIdeal_of_star_eq_of_q_eq hw.1 hw.2⟩

/-- Chebotarev smoothing prime of `E⁺`: splits in `E` (`η 𝔮 = 1`), does not divide `N`, and has
`𝔮.q ≡ cyc(g₁) (mod ℓ^k)`. -/
theorem exists_prime_cyclotomicChar_congr {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    (g₁ : Gal(New.Ω / E)) (k N : ℕ) [NeZero N] :
    ∃ 𝔮 : FinPlace (maximalRealSubfield E), η 𝔮.asIdeal = 1 ∧
      (N : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal ∧
      (ℓ : ℤ_[ℓ]) ^ k ∣ (𝔮.q : ℤ_[ℓ]) - ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  have h_open_ker : IsOpen (New.OddPart.layerKer ℓ E k : Set Gal(New.Ω / E)) :=
    (New.isOpen_ker_cyclotomicCharMod (Γ := Gal(New.Ω / E)) (N := ℓ ^ k)).out
  have hW_open : IsOpen ((fun g : Gal(New.Ω / E) ↦ g₁⁻¹ * g) ⁻¹'
      (New.OddPart.layerKer ℓ E k : Set Gal(New.Ω / E))) :=
    h_open_ker.preimage (continuous_const.mul continuous_id)
  have hW_ne : ((fun g : Gal(New.Ω / E) ↦ g₁⁻¹ * g) ⁻¹'
      (New.OddPart.layerKer ℓ E k : Set Gal(New.Ω / E))).Nonempty :=
    ⟨g₁, by
      change g₁⁻¹ * g₁ ∈ New.OddPart.layerKer ℓ E k
      rw [inv_mul_cancel]
      exact one_mem _⟩
  obtain ⟨w, hwS, hw_prime, A, hA, σ, hσW, hσ_frob, -⟩ := New.chebotarev hW_open hW_ne
    (S := ({w : FinPlace E | (ℓ : 𝓞 E) ∈ w.asIdeal} ∪ {w : FinPlace E | (N : 𝓞 E) ∈ w.asIdeal}) ∪
      {w : FinPlace E | star w = w ∧ w.q = (w.below (maximalRealSubfield E)).q})
    (((New.finite_natCast_mem (K := E) ℓ).union (New.finite_natCast_mem (K := E) N)).union
      finite_ramified_over_real)
  have hwl : (ℓ : 𝓞 E) ∉ w.asIdeal := fun h ↦ hwS (Or.inl (Or.inl h))
  have hwN : (N : 𝓞 E) ∉ w.asIdeal := fun h ↦ hwS (Or.inl (Or.inr h))
  have hw_ram : ¬(star w = w ∧ w.q = (w.below (maximalRealSubfield E)).q) := fun h ↦ hwS (Or.inr h)
  obtain ⟨f, hf⟩ : ∃ f : ℕ, (w.below (maximalRealSubfield E)).q ^ f = w.q :=
    ⟨_, (w.below (maximalRealSubfield E)).asIdeal.absNorm_pow_inertiaDeg w.asIdeal⟩
  have hq : (w.below (maximalRealSubfield E)).q = w.q := ((Nat.Prime.pow_eq_iff hw_prime).1 hf).1
  have h_below_iff (m : ℕ) : (m : 𝓞 (maximalRealSubfield E)) ∈
      (w.below (maximalRealSubfield E)).asIdeal ↔ (m : 𝓞 E) ∈ w.asIdeal := by
    rw [FinPlace.below, FinPlace.mem_comap, map_natCast]
  have hη1 : η (w.below (maximalRealSubfield E)).asIdeal = 1 :=
    hη.apply_of_split w ((h_below_iff ℓ).not.2 hwl) fun h ↦ hw_ram ⟨h, hq.symm⟩
  refine ⟨w.below (maximalRealSubfield E), hη1, (h_below_iff N).not.2 hwN, ?_⟩
  have hAl : A.valuation (ℓ : New.Ω) = 1 := hA.valuation_natCast_eq_one_iff.2 hwl
  have h_cyc : ((New.cyclotomicChar New.Ω ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (w.q : ℤ_[ℓ]) :=
    hσ_frob.cyclotomicChar_eq ℓ hAl
  have h1 : (ℓ : ℤ_[ℓ]) ^ k ∣
      ((New.cyclotomicChar New.Ω ℓ (g₁⁻¹ * σ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
    have h_mod : PadicInt.toZModPow k
        (((New.cyclotomicChar New.Ω ℓ (g₁⁻¹ * σ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) = 0 := by
      have h_one : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ k) (g₁⁻¹ * σ) = 1 := hσW
      rw [New.cyclotomicCharMod_prime_pow_eq] at h_one
      have h_val := congrArg Units.val h_one
      simpa [sub_eq_zero] using h_val
    rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h_mod
  have h2 : ((New.cyclotomicChar New.Ω ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) -
      ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
      ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) *
        (((New.cyclotomicChar New.Ω ℓ (g₁⁻¹ * σ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) := by
    rw [map_mul, map_inv, Units.val_mul, mul_sub, mul_one, ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul]
  rw [hq, ← h_cyc, h2]
  exact h1.mul_left _

omit [IsCMField E] in
/-- For every prime `ℓ` and every `e : ℕ`, there exist `g ∈ Gal(Ω/E)` and `μ : ℕ` with
`ℓ ^ (μ + 1) ∤ 1 - cyc(g)^(e+1)`. -/
theorem exists_cyclotomicChar_pow_not_dvd {ℓ : ℕ} [New.ThePrime ℓ] (e : ℕ) :
    ∃ (g : Gal(New.Ω / E)) (μ : ℕ),
      ¬(ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ 1 - ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (e + 1) := by
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  obtain ⟨w, hwS, -, A, hA, σ, -, hσ_frob, -⟩ :=
    New.chebotarev (K := E) (W := Set.univ) isOpen_univ Set.univ_nonempty
      (New.finite_natCast_mem (K := E) ℓ)
  have hAl : A.valuation (ℓ : New.Ω) = 1 := hA.valuation_natCast_eq_one_iff.2 hwS
  have h_cyc : ((New.cyclotomicChar New.Ω ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (w.q : ℤ_[ℓ]) :=
    hσ_frob.cyclotomicChar_eq ℓ hAl
  have hq_ne : (1 : ℤ) - (w.q : ℤ) ^ (e + 1) ≠ 0 := by
    have h1 : (1 : ℤ) < (w.q : ℤ) := mod_cast w.one_lt_q
    have h_lt : (1 : ℤ) < (w.q : ℤ) ^ (e + 1) := one_lt_pow₀ h1 (Nat.succ_ne_zero e)
    omega
  refine ⟨σ, padicValInt ℓ ((1 : ℤ) - (w.q : ℤ) ^ (e + 1)), fun h_dvd ↦ ?_⟩
  rw [h_cyc] at h_dvd
  have h_int : ((ℓ : ℤ) ^ (padicValInt ℓ ((1 : ℤ) - (w.q : ℤ) ^ (e + 1)) + 1)) ∣
      (1 : ℤ) - (w.q : ℤ) ^ (e + 1) := by
    refine (PadicInt.pow_p_dvd_int_iff (p := ℓ) _ _).1 ?_
    push_cast
    exact h_dvd
  rcases (padicValInt_dvd_iff _ _).1 h_int with h0 | h_le
  · exact hq_ne h0
  · omega

/-- Inertia groups away from the smoothing prime `𝔮` inside `Gal(Ω/E)`: characters of
`Gal(Ω/H_b)` with values in `ℤ_ℓ / ℓ^B` vanishing on `inertiaAwayFrom E 𝔮` are unramified at every
finite place of `H_b` outside `T = {𝔮}` (and automatically tamely ramified of conductor dividing
`∏_{u | 𝔮} u` since `𝔮 ∤ ℓ`), i.e., `Hom(Cl^T(H_b), ℤ_ℓ / ℓ^B)` — the exact module of
Dasgupta–Kakde (*Ann. of Math.* 197 (2023), Theorem 1.3), without quotienting by primes above `ℓ`. -/
def inertiaAwayFrom (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (𝔮 : FinPlace (maximalRealSubfield E)) : Set Gal(New.Ω / E) :=
  New.inertiaAbove {w : FinPlace E | w.below (maximalRealSubfield E) = 𝔮}ᶜ

lemma inertiaAwayFrom_van {ℓ : ℕ} (𝔮 : FinPlace (maximalRealSubfield E)) (x : Gal(New.Ω / E))
    (hx : x ∈ inertiaAwayFrom E 𝔮) :
    x ∈ New.inertiaAbove (New.placesDividing E ℓ)ᶜ ∨
      ∃ A : New.ClosurePlace, A.valuation (ℓ : New.Ω) < 1 ∧ x ∈ New.decompGroup Gal(New.Ω / E) A := by
  obtain ⟨w, _, A, hA, hxA⟩ := hx
  by_cases hℓ : w ∈ New.placesDividing E ℓ
  · exact Or.inr ⟨A, hA.valuation_natCast_lt_one_iff.2 hℓ, hxA.1⟩
  · exact Or.inl ⟨w, hℓ, A, hA, hxA⟩

lemma inertiaAwayFrom_conj (𝔮 : FinPlace (maximalRealSubfield E))
    (g' x : Gal(New.Ω / E)) (hx : x ∈ inertiaAwayFrom E 𝔮) :
    g'⁻¹ * x * g' ∈ inertiaAwayFrom E 𝔮 := by
  obtain ⟨w, hw, A, hA, hxA⟩ := hx
  refine ⟨w, hw, g'⁻¹ • A, hA.smul g'⁻¹, ?_⟩
  simpa [New.mem_inertiaGroup_iff, inv_inv] using New.IsFrob.conj hxA g'⁻¹

lemma inertiaAwayFrom_star (𝔮 : FinPlace (maximalRealSubfield E))
    (x : Gal(New.Ω / E)) (hx : x ∈ inertiaAwayFrom E 𝔮) :
    New.conjGal x ∈ inertiaAwayFrom E 𝔮 := by
  obtain ⟨w, hw, A, hA, hxA⟩ := hx
  have hw_star : star w ∉ {u : FinPlace E | u.below (maximalRealSubfield E) = 𝔮} := by
    intro h𝔮
    refine hw ?_
    have h_below : (star w).below (maximalRealSubfield E) = w.below (maximalRealSubfield E) := by
      ext y
      change algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) y ∈ (star w).asIdeal ↔ _
      rw [New.mem_star_place]
      have h_st : star (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) y) =
          algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) y :=
        Subtype.ext (New.mem_maximalRealSubfield_iff_star_eq.1 (y : maximalRealSubfield E).2)
      rw [h_st]; rfl
    exact h_below.symm.trans h𝔮
  exact ⟨star w, hw_star, New.conjPlace A, hA.conjPlace_star, New.conjGal_mem_inertiaGroup_iff.2 hxA⟩

/-- **Strong Brumer–Stark statement for odd primes `ℓ ≠ 2`** (Dasgupta–Kakde, *Ann. of Math.* 197
(2023), Theorem 1.3) on the cyclotomic layer `H_b = E(μ_{ℓ^b}) / E⁺`, stated **verbatim over
`ℤ_[ℓ]`** for the exact `T`-smoothed Pontryagin dual `Cl^T(H_b)^{\vee, -}_ℓ`
(`New.OddPart.layerCharsMinus` on `inertiaAwayFrom E 𝔮`) and `New.Selmer.fittingIdeal`.
Base change to any finite free `ℓ`-adic coefficient ring `[New.PadicIntegerRing O ℓ]` is proved
unconditionally below. -/
def StrongBrumerStarkStatement (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ) : Prop :=
  ℓ ≠ 2 → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
  ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
    (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
    (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
    (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
  ∀ z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ, (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
    ∃ θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ,
      (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) ∧
      ∀ B₀ : ℕ, ∃ B, B₀ ≤ B ∧
        ∀ (g : Gal(New.Ω / E)) (m : ℕ), 0 < m →
          (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) →
          (∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) →
          ∃ (r : ℕ) (φ : Fin r → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
              (inertiaAwayFrom_star 𝔮)),
            (∀ x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
                (inertiaAwayFrom_star 𝔮),
              ∃ v : Fin r → (ℤ_[ℓ])[X], x = ∑ i, aeval (New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ])
                (b := b) (B := B) (inertiaAwayFrom_conj 𝔮)
                (inertiaAwayFrom_star 𝔮) g) (v i) (φ i)) ∧
            ∃ θ' ∈ New.Selmer.fittingIdeal (New.OddPart.relationsOf
                (New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
                  (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g) φ),
              (X ^ m - 1 : (ℤ_[ℓ])[X]) ∣ θ' - ∑ i : Fin m,
                C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
                  θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ)

omit [IsCMField E] in
/-- For an odd prime `ℓ ≠ 2`, `Gal(E(μ_{ℓ^b}) / E)` is cyclic, and by Chebotarev we can pick a
generator `g` whose `ℓ`-adic cyclotomic character is a natural number `q > 1` (hence not a root
of unity, so `(cyc(g) ^ e) ^ m ≠ 1` for every `e ≠ 0`). -/
theorem exists_layer_generator {ℓ : ℕ} [New.ThePrime ℓ] (hℓ : ℓ ≠ 2) (b : ℕ) :
    ∃ (g : Gal(New.Ω / E)) (m q : ℕ), 0 < m ∧ 1 < q ∧
      ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (q : ℤ_[ℓ]) ∧
      (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) ∧
      ∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i := by
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero _ h_prime.ne_zero⟩
  let χ : Gal(New.Ω / E) →* (ZMod (ℓ ^ b))ˣ :=
    New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)
  have : IsCyclic (ZMod (ℓ ^ b))ˣ := ZMod.isCyclic_units_of_prime_pow ℓ h_prime hℓ b
  have : IsCyclic χ.range := inferInstance
  obtain ⟨⟨_, g₀, rfl⟩, hg₀⟩ := IsCyclic.exists_generator (α := χ.range)
  have h_open_ker : IsOpen (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E)) :=
    (New.isOpen_ker_cyclotomicCharMod (Γ := Gal(New.Ω / E)) (N := ℓ ^ b)).out
  have hW_open : IsOpen ((fun σ : Gal(New.Ω / E) ↦ g₀⁻¹ * σ) ⁻¹'
      (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E))) :=
    h_open_ker.preimage (continuous_const.mul continuous_id)
  have hW_ne : ((fun σ : Gal(New.Ω / E) ↦ g₀⁻¹ * σ) ⁻¹'
      (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E))).Nonempty :=
    ⟨g₀, by change g₀⁻¹ * g₀ ∈ New.OddPart.layerKer ℓ E b; rw [inv_mul_cancel]; exact one_mem _⟩
  obtain ⟨w, hwS, -, A, hA, g, hgW, hg_frob, -⟩ :=
    New.chebotarev hW_open hW_ne (New.finite_natCast_mem (K := E) ℓ)
  have hAl : A.valuation (ℓ : New.Ω) = 1 := hA.valuation_natCast_eq_one_iff.2 hwS
  have h_cyc : ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (w.q : ℤ_[ℓ]) :=
    hg_frob.cyclotomicChar_eq ℓ hAl
  have hχ_eq : χ g = χ g₀ := by
    have h1 : χ (g₀⁻¹ * g) = 1 := hgW
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  refine ⟨g, orderOf (χ g), w.q, orderOf_pos _, w.one_lt_q, h_cyc, fun x ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hg₀ ⟨χ x, x, rfl⟩
    have h_zpow : (χ g) ^ k = χ x := by
      rw [hχ_eq]
      exact congrArg Subtype.val hk
    have h_ord_pos : 0 < orderOf (χ g) := orderOf_pos _
    have h_mod_nn : 0 ≤ k % (orderOf (χ g) : ℤ) :=
      Int.emod_nonneg k (Int.natCast_ne_zero.2 h_ord_pos.ne')
    refine ⟨(k % (orderOf (χ g) : ℤ)).toNat, ?_⟩
    have hi' : χ g ^ (k % (orderOf (χ g) : ℤ)).toNat = χ x := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h_mod_nn, zpow_mod_orderOf, h_zpow]
    change χ ((g ^ (k % (orderOf (χ g) : ℤ)).toNat)⁻¹ * x) = 1
    rw [map_mul, map_inv, map_pow, hi', inv_mul_cancel]
  · change χ (g ^ i) = 1 ↔ _
    rw [map_pow, orderOf_dvd_iff_pow_eq_one]

omit [NumberField E] [IsCMField E] in
private lemma pow_dvd_val_layerClass_sub {ℓ : ℕ} [New.ThePrime ℓ] {O : Type} [CommRing O]
    [New.PadicIntegerRing O ℓ] {b : ℕ} (x : Gal(New.Ω / E)) (ε : Bool) :
    (ℓ : O) ^ b ∣
      ((((layerClass ℓ E b x ε).1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : O) -
        (bif ε then (-1 : O) else 1) * New.Selmer.cyclotomicInv ℓ E O x⁻¹ := by
  set u : ℤ_[ℓ] := ((New.cyclotomicChar New.Ω ℓ x : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
  set v : ℕ := ((layerClass ℓ E b x ε).1 : ZMod (ℓ ^ b)).val
  have h_mod : PadicInt.toZModPow b ((v : ℤ_[ℓ]) - (bif ε then (-1 : ℤ_[ℓ]) else 1) * u) = 0 := by
    have h_cyc : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x =
        Units.map (PadicInt.toZModPow b).toMonoidHom (New.cyclotomicChar New.Ω ℓ x) := by
      rw [New.cyclotomicCharMod_prime_pow_eq]; rfl
    have hv : (v : ZMod (ℓ ^ b)) = ((layerClass ℓ E b x ε).1 : ZMod (ℓ ^ b)) :=
      ZMod.natCast_zmod_val _
    rw [map_sub, map_natCast, map_mul, hv]
    cases ε <;> simp [layerClass, h_cyc, u, mul_comm]
  have h_dvd_z : (ℓ : ℤ_[ℓ]) ^ b ∣ (v : ℤ_[ℓ]) - (bif ε then (-1 : ℤ_[ℓ]) else 1) * u := by
    rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h_mod
  have h_map := map_dvd (algebraMap ℤ_[ℓ] O) h_dvd_z
  have h_inv : New.Selmer.cyclotomicInv ℓ E O x⁻¹ = algebraMap ℤ_[ℓ] O u := by
    simp [New.Selmer.cyclotomicInv, u]
  cases ε <;> simpa [h_inv] using h_map

omit [NumberField E] [IsCMField E] in
private lemma sum_eq_sum_layerClass_pow {ℓ b : ℕ} [New.ThePrime ℓ] {M : Type*} [AddCommMonoid M]
    {g : Gal(New.Ω / E)} {m : ℕ} (hm : 0 < m)
    (hgen : ∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b)
    (hord : ∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i)
    (F : (ZMod (ℓ ^ b))ˣ × ℤˣ → M)
    (hF : ∀ p, (¬∃ (x : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b x ε = p) → F p = 0) :
    ∑ p, F p = ∑ i : Fin m, (F (layerClass ℓ E b (g ^ (i : ℕ)) false) +
      F (layerClass ℓ E b (g ^ (i : ℕ)) true)) := by
  classical
  let f : Fin m × Bool → (ZMod (ℓ ^ b))ˣ × ℤˣ := fun k ↦ layerClass ℓ E b (g ^ (k.1 : ℕ)) k.2
  have h_lt : ∀ i j : Fin m, (i : ℕ) ≤ j →
      (g ^ (i : ℕ))⁻¹ * g ^ (j : ℕ) ∈ New.OddPart.layerKer ℓ E b → (i : ℕ) = j := by
    intro i j hle hk
    have h1 : (g ^ (i : ℕ))⁻¹ * g ^ (j : ℕ) = g ^ ((j : ℕ) - i) := by
      rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' hle]
    rw [h1, hord] at hk
    have h2 := Nat.eq_zero_of_dvd_of_lt hk (by omega)
    omega
  have hf : Function.Injective f := by
    rintro ⟨i, ε⟩ ⟨j, ε'⟩ h
    obtain ⟨hε, hk⟩ := layerClass_eq_iff.1 h
    have hij : (i : ℕ) = j := by
      rcases le_total (i : ℕ) j with hle | hle
      · exact h_lt i j hle hk
      · have hk' : (g ^ (j : ℕ))⁻¹ * g ^ (i : ℕ) ∈ New.OddPart.layerKer ℓ E b := by
          have h_inv := inv_mem hk
          rwa [mul_inv_rev, inv_inv] at h_inv
        exact (h_lt j i hle hk').symm
    exact Prod.ext (Fin.ext hij) hε
  have h_range : ∀ p ∈ (Finset.univ : Finset ((ZMod (ℓ ^ b))ˣ × ℤˣ)),
      p ∉ (Finset.univ : Finset (Fin m × Bool)).image f → F p = 0 := by
    intro p _ hp
    refine hF p ?_
    rintro ⟨x, ε, rfl⟩
    obtain ⟨i, hi⟩ := hgen x
    refine hp (Finset.mem_image.2 ⟨(⟨i % m, Nat.mod_lt _ hm⟩, ε), Finset.mem_univ _, ?_⟩)
    refine layerClass_eq_iff.2 ⟨rfl, ?_⟩
    have hgi : g ^ i = g ^ (i % m) * g ^ (m * (i / m)) := by
      rw [← pow_add, Nat.mod_add_div]
    have h1 : (g ^ (i % m))⁻¹ * x = g ^ (m * (i / m)) * ((g ^ i)⁻¹ * x) := by
      rw [hgi]; group
    rw [h1]
    exact mul_mem ((hord _).2 (dvd_mul_right m _)) hi
  rw [← Finset.sum_subset (Finset.subset_univ _) h_range,
    Finset.sum_image (fun x _ y _ h ↦ hf h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  exact add_comm _ _

private lemma dvd_term_sub {R : Type*} [CommRing R] {d A νp νm : R} (tp tm : R) (i e : ℕ)
    (hp : d ∣ νp - A ^ i) (hm : d ∣ νm - (-1) * A ^ i) :
    d ∣ (tp - tm) * (A ^ e) ^ i -
      (tp * 1 ^ (e + 1) * νp ^ e + tm * (-1) ^ (e + 1) * νm ^ e) := by
  have hp' : d ∣ νp ^ e - (A ^ i) ^ e := hp.trans (sub_dvd_pow_sub_pow _ _ e)
  have hm' : d ∣ νm ^ e - ((-1) * A ^ i) ^ e := hm.trans (sub_dvd_pow_sub_pow _ _ e)
  have key : (-1 : R) ^ (e + 1) * ((-1) * A ^ i) ^ e = -(A ^ i) ^ e := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Odd.neg_one_pow ⟨e, by ring⟩]
    ring
  have h_eq : (tp - tm) * (A ^ e) ^ i -
      (tp * 1 ^ (e + 1) * νp ^ e + tm * (-1) ^ (e + 1) * νm ^ e) =
      -(tp * (νp ^ e - (A ^ i) ^ e)) -
        tm * (-1) ^ (e + 1) * (νm ^ e - ((-1) * A ^ i) ^ e) := by
    linear_combination (-tm) * key
  rw [h_eq]
  exact dvd_sub (dvd_neg.2 (hp'.mul_left _)) (hm'.mul_left _)

omit [NumberField E] [IsCMField E] in
theorem pow_dvd_stickelbergerPoly_eval_sub {ℓ b : ℕ} [New.ThePrime ℓ] {O : Type} [CommRing O]
    [New.PadicIntegerRing O ℓ] (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ)
    (hθ0 : ∀ p, (¬∃ (x : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b x ε = p) → θ p = 0)
    {g : Gal(New.Ω / E)} {m : ℕ} (hm : 0 < m)
    (hgen : ∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b)
    (hord : ∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) (e : ℕ) :
    (ℓ : O) ^ b ∣ (∑ i : Fin m, C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
        θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : O) * X ^ (i : ℕ)).eval
          (New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ e) -
      (((∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p * ((p.2 : ℤˣ) : ℤ) ^ (e + 1) *
        ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) ^ e : ℤ)) : O) := by
  have h_sum := sum_eq_sum_layerClass_pow (M := O) hm hgen hord
    (fun p ↦ (θ p : O) * (((p.2 : ℤˣ) : ℤ) : O) ^ (e + 1) *
      ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : O) ^ e)
    (fun p hp ↦ by
      change (θ p : O) * _ * _ = 0
      rw [hθ0 p hp, Int.cast_zero, zero_mul, zero_mul])
  have h_cast : (((∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p * ((p.2 : ℤˣ) : ℤ) ^ (e + 1) *
      ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) ^ e : ℤ)) : O) =
      ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, (θ p : O) * (((p.2 : ℤˣ) : ℤ) : O) ^ (e + 1) *
        ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : O) ^ e := by
    push_cast
    rfl
  rw [h_cast, h_sum, eval_finsetSum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  have hp := pow_dvd_val_layerClass_sub (O := O) (b := b) (g ^ (i : ℕ)) false
  have hm' := pow_dvd_val_layerClass_sub (O := O) (b := b) (g ^ (i : ℕ)) true
  have hA : New.Selmer.cyclotomicInv ℓ E O (g ^ (i : ℕ))⁻¹ =
      New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ (i : ℕ) := by
    rw [← inv_pow, map_pow]
  have hδp : (((layerClass ℓ E b (g ^ (i : ℕ)) false).2 : ℤˣ) : ℤ) = 1 := by simp [layerClass]
  have hδm : (((layerClass ℓ E b (g ^ (i : ℕ)) true).2 : ℤˣ) : ℤ) = -1 := by simp [layerClass]
  simp only [Bool.cond_false, Bool.cond_true, one_mul, hA] at hp hm'
  have h_term := dvd_term_sub (θ (layerClass ℓ E b (g ^ (i : ℕ)) false) : O)
    (θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : O) (i : ℕ) e hp hm'
  rw [hδp, hδm]
  push_cast
  exact h_term

omit [Algebra E New.Ω] in
theorem not_pow_dvd_stickelbergerInt {ℓ b e V : ℕ} [New.ThePrime ℓ] (hVb : V + 1 ≤ b)
    (hDR : DeligneRibetStatement ℓ E b e (V + 1))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z₀ zₑ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz₀ : ∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z₀ p))
    (hzₑ : ∀ p, IsDirichletValue (classCoeff ℓ η b p) (-(e : ℂ)) (zₑ p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ} (hθ : ∀ p, (θ p : ℂ) = z₀ p - (𝔮.q : ℂ) * z₀ (p * q₀⁻¹))
    {Λ : ℂ} (hΛ : IsDirichletValue (fun I ↦ ((η I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ)) Λ)
    {s : ℚ} (hs : (s : ℂ) = (1 - ((η 𝔮.asIdeal : ℤ) : ℂ) ^ (e + 1) * (𝔮.q : ℂ) ^ (e + 1)) * Λ)
    (hs0 : s ≠ 0) (hsV : padicValRat ℓ s ≤ V) :
    ¬(ℓ : ℤ) ^ (V + 1) ∣ ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p * ((p.2 : ℤˣ) : ℤ) ^ (e + 1) *
      ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) ^ e := by
  obtain ⟨a, c, hc, h_eq⟩ := hDR hVb η hη 𝔮 q₀ hq₁ hq₂ z₀ zₑ hz₀ hzₑ
    (fun p ↦ ((p.2 : ℤˣ) : ℤ) ^ (e + 1))
  set C : ℤ := ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p * ((p.2 : ℤˣ) : ℤ) ^ (e + 1) *
    ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) ^ e with hC
  have h_first : ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, ((((p.2 : ℤˣ) : ℤ) ^ (e + 1) : ℤ) : ℂ) *
      ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℂ) ^ e *
        (z₀ p - (𝔮.q : ℂ) * z₀ (p * q₀⁻¹)) = (C : ℂ) := by
    rw [hC]
    push_cast
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← hθ p]; ring
  have h_second : ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, ((((p.2 : ℤˣ) : ℤ) ^ (e + 1) : ℤ) : ℂ) *
      (zₑ p - (𝔮.q : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹)) = (s : ℂ) := by
    rw [hs, ← sum_smoothed_eq hη hq₂ hzₑ hΛ]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Int.cast_pow]
  rw [h_first, h_second] at h_eq
  have h_rat : (c : ℚ) * ((C : ℚ) - s) = (ℓ : ℚ) ^ (V + 1) * a := by
    have h_cast : (((c : ℚ) * ((C : ℚ) - s) : ℚ) : ℂ) = (((ℓ : ℚ) ^ (V + 1) * a : ℚ) : ℂ) := by
      push_cast; exact h_eq
    exact_mod_cast h_cast
  have hc0 : (c : ℚ) ≠ 0 := fun h ↦ hc ((by exact_mod_cast h : c = 0) ▸ dvd_zero ℓ)
  set m : ℤ := c * C - (ℓ : ℤ) ^ (V + 1) * a with hm_def
  have hm : (m : ℚ) = c * s := by rw [hm_def]; push_cast; linarith
  have hm0 : m ≠ 0 := fun h ↦ mul_ne_zero hc0 hs0 (by rw [← hm, h, Int.cast_zero])
  have h_val : padicValInt ℓ m ≤ V := by
    have h1 : padicValRat ℓ (m : ℚ) = padicValRat ℓ (c : ℚ) + padicValRat ℓ s := by
      rw [hm, padicValRat.mul hc0 hs0]
    have h2 : padicValRat ℓ (c : ℚ) = 0 := by
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hc, Nat.cast_zero]
    have h3 : padicValRat ℓ (m : ℚ) = padicValInt ℓ m := padicValRat.of_int
    have h6 : ((padicValInt ℓ m : ℕ) : ℤ) ≤ (V : ℤ) := by rw [← h3, h1, h2, zero_add]; exact hsV
    exact Nat.cast_le.1 h6
  intro h_dvd
  have hm_dvd : (ℓ : ℤ) ^ (V + 1) ∣ m := by
    rw [hm_def]
    exact dvd_sub (h_dvd.mul_left _) (dvd_mul_right _ _)
  rcases (padicValInt_dvd_iff (V + 1) m).1 hm_dvd with h0 | h_le
  · exact hm0 h0
  · omega

private lemma intCast_dvd_and_not_pow_dvd {ℓ : ℕ} [New.ThePrime ℓ] {O : Type} [CommRing O]
    [New.PadicIntegerRing O ℓ] {C : ℤ} {V Y : ℕ} (hC : ¬(ℓ : ℤ) ^ (V + 1) ∣ C)
    (hY : ℓ ^ V ∣ Y) :
    ((C : ℤ) : O) ∣ (Y : O) ∧ (∀ b : ℕ, V < b → ¬(ℓ : O) ^ b ∣ ((C : ℤ) : O)) := by
  have h_prime : ℓ.Prime := Fact.out
  have h_nonunit : ¬IsUnit (ℓ : O) := fun h ↦ by
    have h1 : IsUnit (algebraMap ℤ_[ℓ] O (ℓ : ℤ_[ℓ])) := by rwa [map_natCast]
    exact PadicInt.p_nonunit (IsUnit.of_map (algebraMap ℤ_[ℓ] O) _ h1)
  have hC0 : C ≠ 0 := fun h ↦ hC (h ▸ dvd_zero _)
  obtain ⟨j, u, hu, hCn⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hC0) ℓ h_prime.ne_one
  have hj : j ≤ V := by
    by_contra h
    refine hC ?_
    have h1 : ℓ ^ (V + 1) ∣ C.natAbs := by
      rw [hCn]; exact (pow_dvd_pow ℓ (by omega)).mul_right u
    have h3 : ((ℓ ^ (V + 1) : ℕ) : ℤ) ∣ C := Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 h1)
    rwa [Nat.cast_pow] at h3
  have hu_unit : IsUnit (u : O) := by
    have h_u : IsUnit (u : ℤ_[ℓ]) :=
      PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
        ((Nat.Prime.coprime_iff_not_dvd h_prime).2 hu))
    simpa using h_u.map (algebraMap ℤ_[ℓ] O)
  obtain ⟨w, hw, hCw⟩ : ∃ w : O, IsUnit w ∧ ((C : ℤ) : O) = (ℓ : O) ^ j * w := by
    have hn : ((C.natAbs : ℕ) : O) = (ℓ : O) ^ j * (u : O) := by rw [hCn, Nat.cast_mul, Nat.cast_pow]
    rcases Int.natAbs_eq C with h | h
    · refine ⟨u, hu_unit, ?_⟩
      rw [← hn]
      have h' := congrArg (Int.cast : ℤ → O) h
      simpa using h'
    · refine ⟨-u, hu_unit.neg, ?_⟩
      rw [mul_neg, ← hn]
      have h' := congrArg (Int.cast : ℤ → O) h
      simpa using h'
  refine ⟨?_, fun b hb h ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hY
    have h_pow : (ℓ : O) ^ V = (ℓ : O) ^ j * (ℓ : O) ^ (V - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hj]
    rw [hCw, hy, Nat.cast_mul, Nat.cast_pow, h_pow, mul_assoc]
    exact mul_dvd_mul_left _ hw.dvd
  · rw [hCw] at h
    have h2 : (ℓ : O) ^ j * (ℓ : O) ∣ (ℓ : O) ^ j * w := by
      rw [← pow_succ]
      exact (pow_dvd_pow _ (by omega)).trans h
    have hl0 : (ℓ : O) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 h_prime.ne_zero)
    exact h_nonunit (isUnit_of_dvd_unit ((mul_dvd_mul_iff_left hl0).1 h2) hw)

/-- **Base change of `layerCharsMinus` and its `O[X]`-Fitting ideal from `ℤ_[ℓ]` to any finite free
`ℓ`-adic integer ring `[New.PadicIntegerRing O ℓ]`:** since `O` is finite free over `ℤ_[ℓ]`, a
`ℤ_[ℓ][X]`-generating family `φ` for `layerCharsMinus (O := ℤ_[ℓ])` maps along `ℤ_[ℓ] → O` to an
`O[X]`-generating family `φ_O` for `layerCharsMinus (O := O)`, and `Polynomial.map (algebraMap ℤ_[ℓ] O)`
carries `fittingIdeal (relationsOf G φ)` into `fittingIdeal (relationsOf G_O φ_O)`. -/
private lemma layerCharsMinus_baseChange {ℓ b B m r : ℕ} [New.ThePrime ℓ]
    {I : Set Gal(New.Ω / E)} (hI_conj : ∀ g' x, x ∈ I → g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g : Gal(New.Ω / E))
    (O : Type) [CommRing O] [New.PadicIntegerRing O ℓ]
    (φ : Fin r → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B) hI_star)
    (h_gen : ∀ x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B) hI_star,
      ∃ v : Fin r → (ℤ_[ℓ])[X], x = ∑ i, aeval (New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ])
        (b := b) (B := B) hI_conj hI_star g) (v i) (φ i))
    {θ' S_Z : (ℤ_[ℓ])[X]}
    (hθ' : θ' ∈ New.Selmer.fittingIdeal (New.OddPart.relationsOf
      (New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B) hI_conj hI_star g) φ))
    (hS : (X ^ m - 1 : (ℤ_[ℓ])[X]) ∣ θ' - S_Z) :
    ∃ (φO : Fin r → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star),
      (∀ x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star,
        ∃ v : Fin r → O[X], x = ∑ i, aeval (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O)
          (b := b) (B := B) hI_conj hI_star g) (v i) (φO i)) ∧
      ∃ θO ∈ New.Selmer.fittingIdeal (New.OddPart.relationsOf
          (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI_conj hI_star g) φO),
        (X ^ m - 1 : O[X]) ∣ θO - S_Z.map (algebraMap ℤ_[ℓ] O) := by
  classical
  let f : ℤ_[ℓ] →+* O := algebraMap ℤ_[ℓ] O
  let GZ : Module.End ℤ_[ℓ] (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
      hI_star) :=
    New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B) hI_conj hI_star g
  let GO : Module.End O (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) :=
    New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI_conj hI_star g
  let qMap : New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ B) →+* New.QuotSpan ((ℓ : O) ^ B) :=
    Ideal.Quotient.lift (Ideal.span {(ℓ : ℤ_[ℓ]) ^ B})
      ((Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B})).comp f) fun a ha ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      exact ⟨f c, by simp [f]⟩
  have hqMap_smul (c : ℤ_[ℓ]) (y : New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ B)) :
      qMap (c • y) = f c • qMap y := by
    induction y using Submodule.Quotient.induction_on with
    | _ a =>
      change qMap (Ideal.Quotient.mk _ (c * a)) =
        Ideal.Quotient.mk _ (f c * f a)
      simp [qMap]
  let mapMinus : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B) hI_star →+
      New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star :=
    { toFun := fun ψ ↦ ⟨⟨fun y u ↦ qMap (ψ.1.1 y u), by
        obtain ⟨h1, h2, h3⟩ := ψ.1.2
        refine ⟨h1.comp fun m u ↦ qMap (m u), fun x y ↦ ?_, fun x hx ↦ ?_⟩
        · funext u; simp [h2 x y, map_add]
        · funext u; simp [h3 x hx]⟩, by
        have h_odd := LinearMap.mem_ker.1 ψ.2
        refine LinearMap.mem_ker.2 (Subtype.ext (funext fun x ↦ funext fun u ↦ ?_))
        have h_eq := congrFun (congrFun (congrArg (fun t ↦ t.1) h_odd) x) u
        change qMap (ψ.1.1 _ u) + qMap (ψ.1.1 x u) = 0
        rw [← map_add]
        exact (congrArg qMap h_eq).trans (map_zero qMap)⟩
      map_zero' := Subtype.ext (Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_zero qMap))
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_add qMap _ _)) }
  have hmap_smul (c : ℤ_[ℓ])
      (ψ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B) hI_star) :
      mapMinus (c • ψ) = f c • mapMinus ψ :=
    Subtype.ext (Subtype.ext (funext fun x ↦ funext fun u ↦ hqMap_smul c (ψ.1.1 x u)))
  have hmap_G (ψ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B) hI_star) :
      mapMinus (GZ ψ) = GO (mapMinus ψ) := rfl
  have hmap_aeval (P : (ℤ_[ℓ])[X])
      (ψ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B) hI_star) :
      mapMinus (aeval GZ P ψ) = aeval GO (P.map f) (mapMinus ψ) := by
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [Polynomial.map_add, map_add (aeval GZ), map_add (aeval GO),
        LinearMap.add_apply, LinearMap.add_apply, map_add mapMinus, ihp, ihq]
    | monomial n c =>
      rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial,
        mul_apply_eq_comp, mul_apply_eq_comp, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, hmap_smul]
      congr 1
      induction n with
      | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]
      | succ k ihk =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hmap_G, ihk]
  let φO : Fin r → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star :=
    fun i ↦ mapMinus (φ i)
  refine ⟨φO, ?_, ?_⟩
  · -- Finite free `ℤ_[ℓ]`-basis of `O` splits every `O`-valued character into `ℤ_[ℓ]`-valued ones.
    let bas := Module.Free.chooseBasis ℤ_[ℓ] O
    let : Fintype (Module.Free.ChooseBasisIndex ℤ_[ℓ] O) :=
      Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[ℓ] O)
    let coordQ (k : Module.Free.ChooseBasisIndex ℤ_[ℓ] O) :
        New.QuotSpan ((ℓ : O) ^ B) →ₗ[ℤ_[ℓ]] New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ B) :=
      Submodule.mapQ ((Ideal.span {(ℓ : O) ^ B}).restrictScalars ℤ_[ℓ])
        (Ideal.span {(ℓ : ℤ_[ℓ]) ^ B}) (bas.coord k) fun a ha ↦ by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ha
        have h_smul : a = ((ℓ : ℤ_[ℓ]) ^ B) • c := by
          rw [hc, Algebra.smul_def]; simp
        rw [Submodule.mem_comap, h_smul, map_smul, smul_eq_mul]
        exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
    have h_decomp (y : New.QuotSpan ((ℓ : O) ^ B)) :
        ∑ k, bas k • qMap (coordQ k y) = y := by
      induction y using Submodule.Quotient.induction_on with
      | _ a =>
        have h_term (k : Module.Free.ChooseBasisIndex ℤ_[ℓ] O) :
            bas k • qMap (coordQ k (Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B}) a)) =
              Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B}) (bas.repr a k • bas k) := by
          change bas k • Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B}) (f (bas.coord k a)) =
            Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B}) (bas.repr a k • bas k)
          rw [Algebra.smul_def, mul_comm, ← Ideal.Quotient.algebraMap_eq, ← map_mul,
            Algebra.smul_def]
          rfl
        calc ∑ k, bas k • qMap (coordQ k (Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B}) a))
            = ∑ k, Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B}) (bas.repr a k • bas k) :=
              Finset.sum_congr rfl fun k _ ↦ h_term k
          _ = Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B}) (∑ k, bas.repr a k • bas k) :=
              (map_sum (Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B})) _ _).symm
          _ = Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ B}) a :=
              congrArg _ (bas.sum_repr a)
    intro x
    let xComp (k : Module.Free.ChooseBasisIndex ℤ_[ℓ] O) :
        New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B) hI_star :=
      ⟨⟨fun y u ↦ coordQ k (x.1.1 y u), by
        obtain ⟨h1, h2, h3⟩ := x.1.2
        refine ⟨h1.comp fun m u ↦ coordQ k (m u), fun y z ↦ ?_, fun y hy ↦ ?_⟩
        · funext u; simp [h2 y z, map_add]
        · funext u; simp [h3 y hy]⟩, by
        have h_odd := LinearMap.mem_ker.1 x.2
        refine LinearMap.mem_ker.2 (Subtype.ext (funext fun y ↦ funext fun u ↦ ?_))
        have h_eq := congrFun (congrFun (congrArg (fun t ↦ t.1) h_odd) y) u
        change coordQ k (x.1.1 _ u) + coordQ k (x.1.1 y u) = 0
        rw [← map_add]
        exact (congrArg (coordQ k) h_eq).trans (map_zero _)⟩
    have hx_sum : x = ∑ k, bas k • mapMinus (xComp k) := by
      refine Subtype.ext (Subtype.ext (funext fun y ↦ funext fun u ↦ ?_))
      have h_eval : ∀ S : Finset (Module.Free.ChooseBasisIndex ℤ_[ℓ] O),
          (∑ k ∈ S, bas k • mapMinus (xComp k)).1.1 y u =
            ∑ k ∈ S, bas k • qMap (coordQ k (x.1.1 y u)) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => rfl
        | insert a S ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (bas a • qMap (coordQ a (x.1.1 y u)) + ·) ih
      rw [h_eval Finset.univ, h_decomp]
    choose v hv using fun k ↦ h_gen (xComp k)
    refine ⟨fun i ↦ ∑ k, C (bas k) * (v k i).map f, ?_⟩
    rw [hx_sum]
    calc ∑ k, bas k • mapMinus (xComp k)
        = ∑ k, bas k • ∑ i, aeval GO ((v k i).map f) (φO i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hv k, map_sum]
          exact congrArg (bas k • ·) (Finset.sum_congr rfl fun i _ ↦ hmap_aeval (v k i) (φ i))
      _ = ∑ k, ∑ i, aeval GO (C (bas k) * (v k i).map f) (φO i) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, aeval_C, mul_apply_eq_comp, Module.algebraMap_end_apply]
      _ = ∑ i, ∑ k, aeval GO (C (bas k) * (v k i).map f) (φO i) := Finset.sum_comm
      _ = ∑ i, aeval GO (∑ k, C (bas k) * (v k i).map f) (φO i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sum (aeval GO), LinearMap.sum_apply]
  · -- Map `θ' ∈ fittingIdeal (relationsOf GZ φ)` along `F = Polynomial.mapRingHom f`.
    let F : (ℤ_[ℓ])[X] →+* O[X] := Polynomial.mapRingHom f
    have h_rel_map : ∀ v ∈ New.OddPart.relationsOf GZ φ,
        (fun i ↦ F (v i)) ∈ New.OddPart.relationsOf GO φO := fun v hv ↦ by
      change ∑ i, aeval GO ((v i).map f) (mapMinus (φ i)) = 0
      have hv' : ∑ i, aeval GZ (v i) (φ i) = 0 := hv
      calc ∑ i, aeval GO ((v i).map f) (mapMinus (φ i))
          = ∑ i, mapMinus (aeval GZ (v i) (φ i)) :=
            Finset.sum_congr rfl fun i _ ↦ (hmap_aeval (v i) (φ i)).symm
        _ = mapMinus (∑ i, aeval GZ (v i) (φ i)) := (map_sum mapMinus _ _).symm
        _ = 0 := by rw [hv', map_zero]
    have h_fitt_all : ∀ t ∈ New.Selmer.fittingIdeal (New.OddPart.relationsOf GZ φ),
        F t ∈ New.Selmer.fittingIdeal (New.OddPart.relationsOf GO φO) := fun t ht ↦ by
      induction ht using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨B, hB, rfl⟩ := hx
        rw [RingHom.map_det]
        exact Submodule.subset_span ⟨F.mapMatrix B, fun i ↦ h_rel_map (B i) (hB i), rfl⟩
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add x y _ _ ihx ihy => rw [map_add]; exact Ideal.add_mem _ ihx ihy
      | smul a x _ ih => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ (F a) ih
    refine ⟨F θ', h_fitt_all θ' hθ', ?_⟩
    obtain ⟨q, hq⟩ := hS
    refine ⟨F q, ?_⟩
    have h_eq := congrArg F hq
    simpa [F] using h_eq

/-- **M2 Wave 2A — Complete odd-prime (`ℓ ≠ 2`) `layerTwistedHoms` length bound from
Strong Brumer–Stark `(SBS_odd)` + Deligne–Ribet `(DR)` (zero `Lib.Tate`):**
for any CM field `E`, odd prime `ℓ ≠ 2`, `e : ℕ`, `ℓ`-adic ring `O`, and integer `Y` with
`μ + v_ℓ(Λ) ≤ v_ℓ(Y)` (`ℓ ^ (μ + 1) ∤ 1 - cyc(g₁)^(e+1)`), there exists `b ≥ b₀` such that
`Module.length O (layerTwistedHoms ℓ E O e ν b) ≤ addVal O (Y : O)`. -/
theorem exists_length_layerTwistedHoms_le_of_strongBrumerStark {ℓ e : ℕ} [New.ThePrime ℓ]
    (hℓ : ℓ ≠ 2) (he : e ≠ 0) (hSBS : ∀ b : ℕ, StrongBrumerStarkStatement ℓ E b)
    (hDR : ∀ b n : ℕ, DeligneRibetStatement ℓ E b e n)
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    (hz₀ : ∀ (b : ℕ) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ), ∃ z : ℂ,
      IsDirichletValue (classCoeff ℓ η b p) 0 z)
    (hzₑ : ∀ (b : ℕ) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ), ∃ z : ℂ,
      IsDirichletValue (classCoeff ℓ η b p) (-(e : ℂ)) z)
    {Λ : ℚ} (hΛ : IsDirichletValue (fun I ↦ ((η I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ)) (Λ : ℂ))
    (hΛ0 : Λ ≠ 0) (g₁ : Gal(New.Ω / E)) {μ : ℕ}
    (hμ : ¬(ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ 1 - ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (e + 1))
    {Y : ℕ} (hY : (μ : ℤ) + padicValRat ℓ Λ ≤ padicValRat ℓ (Y : ℚ))
    (O : Type) [CommRing O] [New.PadicIntegerRing O ℓ] (ν b₀ : ℕ) :
    ∃ b, b₀ ≤ b ∧ Module.length O (New.OddPart.layerTwistedHoms ℓ E O e ν b) ≤ addVal O (Y : O) := by
  have h_prime : ℓ.Prime := Fact.out
  by_cases hY0 : Y = 0
  · refine ⟨b₀, le_rfl, ?_⟩
    rw [hY0, Nat.cast_zero, addVal_zero]
    exact le_top
  set V : ℕ := multiplicity ℓ Y with hV
  have hYV : padicValRat ℓ (Y : ℚ) = V := padicValRat.of_nat
  set b : ℕ := max b₀ (max ν (V + 1)) with hb_def
  have hb₀ : b₀ ≤ b := le_max_left _ _
  have hνb : ν ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hVb : V + 1 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  choose z₀ hz₀ using hz₀ b
  choose zₑ hzₑ using hzₑ b
  have : NeZero (Module.finrank ℚ (maximalRealSubfield E) + 1).factorial :=
    ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨𝔮, hη𝔮, h𝔮N, h𝔮_cong⟩ := exists_prime_cyclotomicChar_congr hη g₁ (μ + 1)
    (Module.finrank ℚ (maximalRealSubfield E) + 1).factorial
  have hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r := by
    intro r hr h_mem
    by_contra h_le
    obtain ⟨k, hk⟩ : r ∣ (Module.finrank ℚ (maximalRealSubfield E) + 1).factorial :=
      Nat.dvd_factorial hr.pos (not_lt.1 h_le)
    refine h𝔮N ?_
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h_mem
  obtain ⟨g₀, ε₀, hg₁, hg₂⟩ :=
    exists_layerClass_eq_of_prime hη b 𝔮 (by rw [hη𝔮]; exact one_ne_zero)
  have hq_ne : (1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1) ≠ 0 := by
    have h1 : (1 : ℤ) < (𝔮.q : ℤ) := mod_cast 𝔮.one_lt_q
    have h_lt : (1 : ℤ) < (𝔮.q : ℤ) ^ (e + 1) := one_lt_pow₀ h1 (Nat.succ_ne_zero e)
    omega
  have h_val : padicValInt ℓ ((1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1)) ≤ μ := by
    by_contra h_gt
    have h_dvd : ((ℓ : ℤ) ^ (μ + 1)) ∣ (1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1) :=
      (padicValInt_dvd_iff (μ + 1) _).2 (Or.inr (not_le.1 h_gt))
    have h_dvd' : (ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ (1 : ℤ_[ℓ]) - (𝔮.q : ℤ_[ℓ]) ^ (e + 1) := by
      have h3 := (PadicInt.pow_p_dvd_int_iff (p := ℓ) (μ + 1) _).2 h_dvd
      push_cast at h3
      exact h3
    have h_pow : (ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ (𝔮.q : ℤ_[ℓ]) ^ (e + 1) -
        ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (e + 1) :=
      h𝔮_cong.trans (sub_dvd_pow_sub_pow _ _ _)
    refine hμ ?_
    have h_sum := dvd_add h_dvd' h_pow
    rwa [sub_add_sub_cancel] at h_sum
  set s : ℚ := (1 - (𝔮.q : ℚ) ^ (e + 1)) * Λ with hs_def
  have hq_ne' : (1 : ℚ) - (𝔮.q : ℚ) ^ (e + 1) ≠ 0 := by
    have h4 : (((1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq_ne
    push_cast at h4; exact h4
  have hs0 : s ≠ 0 := mul_ne_zero hq_ne' hΛ0
  have hs : (s : ℂ) =
      (1 - ((η 𝔮.asIdeal : ℤ) : ℂ) ^ (e + 1) * (𝔮.q : ℂ) ^ (e + 1)) * (Λ : ℂ) := by
    rw [hs_def, hη𝔮]; push_cast; ring
  have hs_val : padicValRat ℓ s ≤ V := by
    have h5 : padicValRat ℓ s = padicValRat ℓ ((1 : ℚ) - (𝔮.q : ℚ) ^ (e + 1)) + padicValRat ℓ Λ :=
      padicValRat.mul hq_ne' hΛ0
    have h6 : padicValRat ℓ ((1 : ℚ) - (𝔮.q : ℚ) ^ (e + 1)) =
        padicValInt ℓ ((1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1)) := by
      rw [← padicValRat.of_int]; push_cast; rfl
    have h7 : (padicValInt ℓ ((1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1)) : ℤ) ≤ μ := mod_cast h_val
    rw [h5, h6, ← hYV]
    linarith
  obtain ⟨θ, hθ, h_fit⟩ := hSBS b hℓ η hη 𝔮 (layerClass ℓ E b g₀ ε₀) hg₁ hg₂ hq_char z₀ hz₀
  obtain ⟨B, hB, h_fit⟩ := h_fit (max ν b)
  obtain ⟨g, m, q_gen, hm, hq_gen, hg_cyc, hgen, hord⟩ := exists_layer_generator (E := E) hℓ b
  obtain ⟨r, φZ, h_genZ, θ'Z, hθ'Z, hSZ⟩ := h_fit g m hm hgen hord
  obtain ⟨φ, h_gen, θ', hθ', hS_map⟩ := layerCharsMinus_baseChange (inertiaAwayFrom_conj 𝔮)
    (inertiaAwayFrom_star 𝔮) g O φZ h_genZ hθ'Z hSZ
  have hθ0 := theta_eq_zero_of_not_exists_layerClass hη hg₁ hg₂ hz₀ hθ
  set a : O := New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ e
  set S_poly : O[X] := ∑ i : Fin m,
    C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
      θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : O) * X ^ (i : ℕ)
  have hS : (X ^ m - 1 : O[X]) ∣ θ' - S_poly := by
    have h_map_S : (∑ i : Fin m,
        C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
          θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ)).map
        (algebraMap ℤ_[ℓ] O) = S_poly := by
      simp [S_poly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
    rwa [h_map_S] at hS_map
  set C_int : ℤ := ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p * ((p.2 : ℤˣ) : ℤ) ^ (e + 1) *
    ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) ^ e
  have h_congr : (ℓ : O) ^ b ∣ S_poly.eval a - (C_int : O) :=
    pow_dvd_stickelbergerPoly_eval_sub (O := O) θ hθ0 hm hgen hord e
  have hC := not_pow_dvd_stickelbergerInt hVb (hDR b (V + 1)) hη hg₁ hg₂ hz₀ hzₑ hθ hΛ hs hs0
    hs_val
  obtain ⟨hCY, hCb⟩ := intCast_dvd_and_not_pow_dvd (O := O) hC (pow_multiplicity_dvd ℓ Y)
  have hCb' : ¬(ℓ : O) ^ b ∣ (C_int : O) := hCb b (by omega)
  have hgm : g ^ m ∈ New.OddPart.layerKer ℓ E b := (hord m).2 dvd_rfl
  -- `(ℓ : O) ^ b ∣ a ^ m - 1` since `g ^ m ∈ layerKer ℓ E b`.
  have h_lb_dvd_am : (ℓ : O) ^ b ∣ a ^ m - 1 := by
    have h_mod : PadicInt.toZModPow b
        (((New.cyclotomicChar New.Ω ℓ (g ^ m) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) = 0 := by
      have h_one : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g ^ m) = 1 := hgm
      rw [New.cyclotomicCharMod_prime_pow_eq] at h_one
      simpa [sub_eq_zero] using congrArg Units.val h_one
    have h_z : (ℓ : ℤ_[ℓ]) ^ b ∣ ((New.cyclotomicChar New.Ω ℓ (g ^ m) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
      rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h_mod
    have h_o : (ℓ : O) ^ b ∣ New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ m - 1 := by
      have h1 := map_dvd (algebraMap ℤ_[ℓ] O) h_z
      simpa [New.Selmer.cyclotomicInv] using h1
    have h_pow : (ℓ : O) ^ b ∣ (New.Selmer.cyclotomicInv ℓ E O g⁻¹ ^ m) ^ e - 1 ^ e :=
      h_o.trans (sub_dvd_pow_sub_pow _ _ e)
    simpa [a, ← pow_mul, mul_comm m e] using h_pow
  -- From `(X ^ m - 1) ∣ θ' - S_poly`, we get `(ℓ : O) ^ b ∣ θ'.eval a - C_int`.
  have h_am_dvd_diff : a ^ m - 1 ∣ θ'.eval a - S_poly.eval a := by
    obtain ⟨q, hq⟩ := hS
    refine ⟨q.eval a, ?_⟩
    have h_ev := congrArg (Polynomial.eval a) hq
    simpa [eval_sub, eval_mul, eval_pow, eval_X, eval_one] using h_ev
  have h_lb_dvd_θ' : (ℓ : O) ^ b ∣ θ'.eval a - (C_int : O) := by
    have h1 := dvd_add (h_lb_dvd_am.trans h_am_dvd_diff) h_congr
    rwa [sub_add_sub_cancel] at h1
  have h_lb_ndvd_θ' : ¬(ℓ : O) ^ b ∣ θ'.eval a := fun h ↦ hCb' (by
    have h1 := dvd_sub h h_lb_dvd_θ'
    rwa [sub_sub_cancel] at h1)
  have h_am_ndvd_θ' : ¬(a ^ m - 1) ∣ θ'.eval a := fun h ↦ h_lb_ndvd_θ' (h_lb_dvd_am.trans h)
  have h_am_ne : a ^ m ≠ 1 := by
    have ha_eq : a = ((q_gen : O) ^ e) := by
      have h1 : New.Selmer.cyclotomicInv ℓ E O g⁻¹ = (q_gen : O) := by
        simp [New.Selmer.cyclotomicInv, hg_cyc]
      simp [a, h1]
    rw [ha_eq, ← pow_mul]
    intro h1
    have h_nat : q_gen ^ (e * m) = 1 := by
      have h2 : ((q_gen ^ (e * m) : ℕ) : O) = ((1 : ℕ) : O) := by simpa using h1
      exact Nat.cast_injective h2
    have h_gt : 1 < q_gen ^ (e * m) := Nat.one_lt_pow (mul_ne_zero he hm.ne') hq_gen
    omega
  have h_len := New.OddPart.length_layerTwistedHoms_le_addVal_eval
    ((le_max_left ν b).trans hB) (inertiaAwayFrom_van 𝔮) (inertiaAwayFrom_conj 𝔮)
    (inertiaAwayFrom_star 𝔮) g hm hgm h_am_ne φ h_gen hθ' h_am_ndvd_θ'
  have h_θ'_dvd_C : θ'.eval a ∣ (C_int : O) := by
    have h_ne0 : θ'.eval a ≠ 0 := fun h0 ↦ h_lb_ndvd_θ' (by rw [h0]; exact dvd_zero _)
    have h_val_lt : addVal O (θ'.eval a) < addVal O ((ℓ : O) ^ b) := by
      by_contra h_ge
      push Not at h_ge
      exact h_lb_ndvd_θ' ((addVal_le_iff_dvd (a := (ℓ : O) ^ b) (b := θ'.eval a)).1 h_ge)
    have h_eq_C : (C_int : O) = θ'.eval a - (θ'.eval a - (C_int : O)) := by ring
    have h_dvd_diff : θ'.eval a ∣ θ'.eval a - (C_int : O) :=
      (addVal_le_iff_dvd.1 (h_val_lt.le.trans (addVal_le_iff_dvd.2 h_lb_dvd_θ')))
    rw [h_eq_C]
    exact dvd_sub dvd_rfl h_dvd_diff
  exact ⟨b, hb₀, h_len.trans ((addVal_le_iff_dvd.2 h_θ'_dvd_C).trans (addVal_le_iff_dvd.2 hCY))⟩

end OddPrimeSBS

/-! ## M2 Wave 2B: Existence of `IsRelSymbol`, Artin's law on principal divisors, dyadic `(BS₂)` annihilation, and `ERH.target2_oddClasses_of_brumerStark_deligneRibet` -/

section DyadicBSAndAssembly

open Module Polynomial IsDiscreteValuationRing Selmer Subgroup
open scoped Pointwise

/-! ### Existence of `IsRelSymbol`, `exists_finset_relPrimes`, and `exists_rat_value_relChar_of_deligneRibet` -/

private lemma exists_monoidHom_asIdeal_eq {K : Type} [Field K] [NumberField K] (a : FinPlace K → ℤ) :
    ∃ η : Ideal (𝓞 K) →* ℤ, ∀ v : FinPlace K, η v.asIdeal = a v := by
  classical
  open IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid in
  let η : Ideal (𝓞 K) →* ℤ :=
    { toFun I := if I = 0 then 0 else ((normalizedFactors I).map (asIdeal.extend a 0)).prod
      map_one' := by simp [↓normalizedFactors_one]
      map_mul' := by aesop (add simp normalizedFactors_mul) }
  exact ⟨η, fun v ↦ by
    open IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid in
    simp [η, ne_bot, asIdeal_injective, normalizedFactors_irreducible, irreducible]⟩

/-- Two primes of a CM field `E` over the same prime of `E⁺` are equal or conjugate. -/
lemma eq_or_eq_star_of_below_eq {E : Type} [Field E] [NumberField E] [IsCMField E]
    {w w' : FinPlace E} (h : w'.below (maximalRealSubfield E) = w.below (maximalRealSubfield E)) :
    w' = w ∨ w' = star w := by
  classical
  let v : FinPlace (maximalRealSubfield E) := w.below (maximalRealSubfield E)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have : w'.asIdeal.LiesOver v.asIdeal :=
    ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h.symm⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : E ≃ₐ[maximalRealSubfield E] E, σ • w.asIdeal = w'.asIdeal :=
    Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal w'.asIdeal
      (E ≃ₐ[maximalRealSubfield E] E)
  have hσ_mem : σ ∈ ({1, IsCMField.complexConj E} : Finset (E ≃ₐ[maximalRealSubfield E] E)) := by
    rw [New.pair_complexConj_eq_univ]
    exact Finset.mem_univ σ
  rw [Finset.mem_insert, Finset.mem_singleton] at hσ_mem
  rcases hσ_mem with rfl | rfl
  · exact .inl (IsDedekindDomain.HeightOneSpectrum.ext (by rw [← hσ, one_smul]))
  · refine .inr (IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_))
    have hx : IsCMField.complexConj E • star x = x := Subtype.ext (star_star (x : E))
    have h_iff := Ideal.smul_mem_pointwise_smul_iff (a := IsCMField.complexConj E)
      (S := w.asIdeal) (x := star x)
    rw [hx, hσ] at h_iff
    rw [New.mem_star_place, h_iff]

/-- The quadratic symbol of `E / E⁺` away from `ℓ` exists for every CM field `E` and `ℓ : ℕ`. -/
theorem exists_isRelSymbol (E : Type) [Field E] [NumberField E] [IsCMField E] (ℓ : ℕ) :
    ∃ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η := by
  classical
  obtain ⟨η, hη⟩ := exists_monoidHom_asIdeal_eq (K := maximalRealSubfield E) fun v ↦
    if (ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal then 0
    else if ∃ w : FinPlace E, w.below (maximalRealSubfield E) = v ∧ star w ≠ w then 1
    else if ∃ w : FinPlace E, w.below (maximalRealSubfield E) = v ∧ w.q = v.q then 0
    else -1
  have h_eq_star (w w' : FinPlace E)
      (h : w'.below (maximalRealSubfield E) = w.below (maximalRealSubfield E))
      (hw : star w = w) : w' = w := by
    rcases eq_or_eq_star_of_below_eq h with rfl | rfl
    · rfl
    · exact hw
  have h_not_split (w : FinPlace E) (hw : star w = w) : ¬∃ w' : FinPlace E,
      w'.below (maximalRealSubfield E) = w.below (maximalRealSubfield E) ∧ star w' ≠ w' := by
    rintro ⟨w', h, hne⟩
    rw [h_eq_star w w' h hw] at hne
    exact hne hw
  refine ⟨η, ⟨fun v hv ↦ ?_, fun w hl hw ↦ ?_, fun w hw hq ↦ ?_, fun w hl hw hq ↦ ?_⟩⟩
  · simp only [hη, hv, ↓reduceIte]
  · have h_split : ∃ w' : FinPlace E,
        w'.below (maximalRealSubfield E) = w.below (maximalRealSubfield E) ∧ star w' ≠ w' :=
      ⟨w, rfl, hw⟩
    simp only [hη, hl, h_split, ↓reduceIte]
  · by_cases hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ (w.below (maximalRealSubfield E)).asIdeal
    · simp only [hη, hl, ↓reduceIte]
    · have h_ram : ∃ w' : FinPlace E,
          w'.below (maximalRealSubfield E) = w.below (maximalRealSubfield E) ∧
            w'.q = (w.below (maximalRealSubfield E)).q := ⟨w, rfl, hq⟩
      simp only [hη, hl, h_not_split w hw, h_ram, ↓reduceIte]
  · have h_not_ram : ¬∃ w' : FinPlace E,
        w'.below (maximalRealSubfield E) = w.below (maximalRealSubfield E) ∧
          w'.q = (w.below (maximalRealSubfield E)).q := by
      rintro ⟨w', h, hq'⟩
      rw [h_eq_star w w' h hw] at hq'
      exact hq hq'
    simp only [hη, hl, h_not_split w hw, h_not_ram, ↓reduceIte]

/-- The finite set of primes of `E⁺` dividing `ℓ` or (when `e` is odd) ramified in `E` exists. -/
theorem exists_finset_relPrimes {E : Type} [Field E] [NumberField E] [IsCMField E]
    {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hε : IsRelSymbol 1 E ε)
    (ℓ : ℕ) [NeZero ℓ] (e : ℕ) :
    ∃ T : Finset (Ideal (𝓞 (maximalRealSubfield E))), (∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) ∧
      ∀ v : FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
        ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0)) := by
  classical
  have h_ram : {v : FinPlace (maximalRealSubfield E) | ε v.asIdeal = 0}.Finite := by
    refine (finite_ramified_over_real (E := E)).image
      (fun w : FinPlace E ↦ w.below (maximalRealSubfield E)) |>.subset fun v hv ↦ ?_
    obtain ⟨w, hw, hs, hq⟩ := hε.exists_ramified_of_apply_eq_zero v hv
    exact ⟨w, ⟨hs, by rw [hw]; exact hq⟩, hw⟩
  have h_fin : {v : FinPlace (maximalRealSubfield E) |
      (ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0)}.Finite :=
    ((New.finite_natCast_mem (K := maximalRealSubfield E) ℓ).union h_ram).subset fun v hv ↦
      hv.imp id fun h ↦ h.2
  refine ⟨h_fin.toFinset.image fun v ↦ v.asIdeal, fun P hP ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hP
    exact ⟨v.isPrime, v.ne_bot⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨v', hv', h_eq⟩
      have h_v : v' = v := IsDedekindDomain.HeightOneSpectrum.ext h_eq
      rw [← h_v]
      exact h_fin.mem_toFinset.1 hv'
    · intro hv
      exact ⟨v, h_fin.mem_toFinset.2 hv, rfl⟩

/-- **M2 Reduction 1 rationality of `L(-e, relChar ε e)` from `DeligneRibetStatement ℓ E 0 e 0`
alone (ZERO `BrumerStarkStatement`, ZERO Chebotarev):** if `Lc ≠ 0` is the value at `-e` (`e ≠ 0`)
of `relChar ε e` and `DeligneRibetStatement ℓ E 0 e 0` holds for a single prime `ℓ`, then `Lc` is
a nonzero rational number. -/
theorem exists_rat_value_relChar_of_deligneRibet {E : Type} [Field E] [NumberField E]
    [IsCMField E] {ℓ e : ℕ} [New.ThePrime ℓ]
    {η ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    (hε : IsRelSymbol 1 E ε) (he : e ≠ 0) (hDR : DeligneRibetStatement ℓ E 0 e 0)
    (hz₀ : ∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, IsDirichletValue (classCoeff ℓ η 0 p) 0 z)
    (hzₑ : ∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, IsDirichletValue (classCoeff ℓ η 0 p) (-(e : ℂ)) z)
    {Lc : ℂ} (hLc0 : Lc ≠ 0)
    (hLc : IsDirichletValue (fun I ↦ ((relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) Lc) :
    ∃ L : ℚ, L ≠ 0 ∧ (L : ℂ) = Lc := by
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  obtain ⟨T, hT, hT_mem⟩ := exists_finset_relPrimes hε ℓ e
  obtain ⟨𝔮₁, 𝔮₂, h𝔮₁, h𝔮₂, h_ne, -, -⟩ := exists_aux_primes_le hε
  obtain ⟨𝔮, h𝔮ε, h𝔮l⟩ : ∃ 𝔮 : FinPlace (maximalRealSubfield E), ε 𝔮.asIdeal ≠ 0 ∧
      (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal := by
    rcases h_ne ℓ h_prime with h1 | h2
    · exact ⟨𝔮₁, h𝔮₁, h1⟩
    · exact ⟨𝔮₂, h𝔮₂, h2⟩
  have hη𝔮 : η 𝔮.asIdeal = ε 𝔮.asIdeal := hη.apply_eq_of_notMem hε 𝔮 h𝔮l
  obtain ⟨q₀, hq₁, hq₂⟩ := hη.exists_class_of_ne_zero 0 𝔮.ne_bot (hη𝔮 ▸ h𝔮ε)
  choose z₀ hz₀ using hz₀
  choose zₑ hzₑ using hzₑ
  have hΛ := isDirichletValue_pow_of_relChar hη hε hT hT_mem hLc
  obtain ⟨a, c, hc, h_eq⟩ := exists_natCast_mul_smoothed_eq_intCast he hDR hη hq₁ hq₂ hz₀ hzₑ hΛ
  set x : ℤ := 1 - η 𝔮.asIdeal ^ (e + 1) * (𝔮.q : ℤ) ^ (e + 1) with hx
  set Eu : ℚ := ∏ P ∈ T, ((1 : ℚ) - (relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e) with hEu
  have hc0 : (c : ℚ) ≠ 0 := fun h ↦ hc ((by exact_mod_cast h : c = 0) ▸ dvd_zero ℓ)
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 : η 𝔮.asIdeal ^ (e + 1) * (𝔮.q : ℤ) ^ (e + 1) = 1 := by rw [hx] at h0; omega
    have h2 : ((𝔮.q : ℤ) ^ (e + 1)) ∣ 1 := Dvd.intro_left _ h1
    have h3 : (1 : ℤ) < (𝔮.q : ℤ) ^ (e + 1) := one_lt_pow₀ (mod_cast 𝔮.one_lt_q) (Nat.succ_ne_zero e)
    have h4 := Int.le_of_dvd one_pos h2
    omega
  have hEu0 : Eu ≠ 0 := prod_relEuler_ne_zero hε he hT
  have h_den0 : ((c : ℚ) * (x : ℚ) * Eu) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc0 (Int.cast_ne_zero.2 hx0)) hEu0
  have h_den0_c : (((c : ℚ) * (x : ℚ) * Eu : ℚ) : ℂ) ≠ 0 := Rat.cast_ne_zero.2 h_den0
  have h_mul : (((c : ℚ) * (x : ℚ) * Eu : ℚ) : ℂ) * Lc = ((a : ℚ) : ℂ) := by
    simp only [hx, hEu]
    push_cast
    linear_combination h_eq
  refine ⟨(a : ℚ) / ((c : ℚ) * (x : ℚ) * Eu), ?_, ?_⟩
  · intro h0
    have h1 : ((((a : ℚ) / ((c : ℚ) * (x : ℚ) * Eu) : ℚ) : ℂ)) = Lc := by
      rw [Rat.cast_div, ← h_mul, mul_div_cancel_left₀ _ h_den0_c]
    rw [h0, Rat.cast_zero] at h1
    exact hLc0 h1.symm
  · rw [Rat.cast_div, ← h_mul, mul_div_cancel_left₀ _ h_den0_c]

/-! ### Artin's law on a principal divisor (zero `Lib.Tate`) -/

private lemma inertiaGroup_le_ker_of_isPlaceOver {Γ K : Type} [Group Γ] [TopologicalSpace Γ]
    [Field K] [NumberField K] [Algebra K New.Ω] [MulSemiringAction Γ New.Ω]
    [New.IsProGalois Γ K New.Ω] {χ : New.QZChar Γ} {v : FinPlace K}
    {A A' : New.ClosurePlace} (hA : New.IsPlaceOver A v) (hA' : New.IsPlaceOver A' v)
    (h : New.inertiaGroup Γ A ≤ New.QZChar.ker χ) :
    New.inertiaGroup Γ A' ≤ New.QZChar.ker χ := by
  obtain ⟨g, rfl⟩ := hA.exists_smul (Γ := Γ) hA'
  intro t ht
  have h1 : g⁻¹ * t * g⁻¹⁻¹ ∈ New.inertiaGroup Γ A := by
    have h2 := (New.mem_inertiaGroup_iff.1 ht).conj g⁻¹
    rwa [show g⁻¹ • g • A = A from inv_smul_smul g A] at h2
  have h3 : New.QZChar.toHom χ (g⁻¹ * t * g⁻¹⁻¹) = 1 := h h1
  have h4 : New.QZChar.toHom χ (g⁻¹ * t * g⁻¹⁻¹) = New.QZChar.toHom χ t := by
    rw [inv_inv, map_mul, map_mul, map_inv,
      mul_comm (New.QZChar.toHom χ g)⁻¹ (New.QZChar.toHom χ t), inv_mul_cancel_right]
  exact h4.symm.trans h3

private lemma val_frob_eq_of_isPlaceOver {Γ K : Type} [Group Γ] [TopologicalSpace Γ]
    [Field K] [NumberField K] [Algebra K New.Ω] [MulSemiringAction Γ New.Ω]
    [New.IsProGalois Γ K New.Ω] {χ : New.QZChar Γ} {v : FinPlace K}
    {A A' : New.ClosurePlace} (hA : New.IsPlaceOver A v) (hA' : New.IsPlaceOver A' v)
    (h : New.inertiaGroup Γ A ≤ New.QZChar.ker χ) {s s' : Γ}
    (hs : New.IsFrob A v.q s) (hs' : New.IsFrob A' v.q s') : χ.val s = χ.val s' := by
  have h' : New.inertiaGroup Γ A' ≤ New.QZChar.ker χ :=
    inertiaGroup_le_ker_of_isPlaceOver hA hA' h
  obtain ⟨g, rfl⟩ := hA.exists_smul (Γ := Γ) hA'
  have h_in : (g * s * g⁻¹)⁻¹ * s' ∈ New.inertiaGroup Γ (g • A) :=
    New.IsFrob.inv_mul_mem_inertiaGroup (hs.conj g) hs'
  have h1 : New.QZChar.toHom χ ((g * s * g⁻¹)⁻¹ * s') = 1 := MonoidHom.mem_ker.1 (h' h_in)
  have h2 : New.QZChar.toHom χ (g * s * g⁻¹) = New.QZChar.toHom χ s := by
    rw [map_mul, map_mul, map_inv, mul_comm (New.QZChar.toHom χ g) (New.QZChar.toHom χ s),
      mul_inv_cancel_right]
  have h3 : New.QZChar.toHom χ s = New.QZChar.toHom χ s' := by
    rw [map_mul, map_inv, h2, inv_mul_eq_one] at h1
    exact h1
  rw [New.QZChar.toHom_apply, New.QZChar.toHom_apply] at h3
  exact Multiplicative.ofAdd.injective h3

open Classical in
/-- **Artin's law on a principal divisor** for any number field `K` and any `χ : New.QZChar Γ`
trivial on complex conjugations, decomposition above `S`, and inertia away from `S`. -/
theorem sum_zsmul_frob_eq_zero_of_divisor {Γ K : Type} [Group Γ] [TopologicalSpace Γ]
    [Field K] [NumberField K] [Algebra K New.Ω] [MulSemiringAction Γ New.Ω]
    [New.IsProGalois Γ K New.Ω] {χ : New.QZChar Γ} {S : Set (FinPlace K)}
    (h_conj : ∀ c : Γ, New.IsComplexConj c → χ.val c = 0)
    (h_decomp : ∀ v ∈ S, New.decompGroup Γ (New.placeOver v) ≤ New.QZChar.ker χ)
    (h_inertia : ∀ v ∉ S, New.inertiaGroup Γ (New.placeOver v) ≤ New.QZChar.ker χ)
    {J : Type*} [Fintype J] {w : J → FinPlace K} (hw : ∀ j, w j ∉ S)
    {A : J → New.ClosurePlace} (hA : ∀ j, New.IsPlaceOver (A j) (w j))
    {s : J → Γ} (hs : ∀ j, New.IsFrob (A j) (w j).q (s j)) {θ : J → ℤ} {x : Kˣ}
    (h_div : ∀ v ∉ S, -((v.valuation K (x : K)).log) = ∑ j with w j = v, θ j) :
    ∑ j, θ j • χ.val (s j) = 0 := by
  classical
  let T : Finset (FinPlace K) := Finset.univ.image w
  have hT (v : FinPlace K) (hv : v ∈ T) : v ∉ S := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact hw j
  have h_ex (v : FinPlace K) : ∃ φ : Γ, New.IsFrob (New.placeOver v) v.q φ :=
    v.isPlaceOver_placeOver.exists_isFrob Γ
  choose φ hφ using h_ex
  have h_law : ∑ v : T, -((v : FinPlace K).valuation K (x : K)).log • χ.val (φ v) = 0 := by
    have h_tors : (0 : ℕ) • χ = 0 := zero_smul _ χ
    refine New.sum_ord_smul_frob_eq_zero (J := T) (w := fun v : T ↦ (v : FinPlace K))
      (A := fun v : T ↦ New.placeOver (v : FinPlace K)) (s := fun v : T ↦ φ v) h_tors
      (New.abelianLift_artinMap_principalIdele_eq_one χ x h_conj) Subtype.val_injective
      (fun v ↦ (v : FinPlace K).isPlaceOver_placeOver) (fun v ↦ hφ v)
      (fun v ↦ h_inertia v (hT v v.property)) fun v hv ↦ Or.inl ?_
    by_cases hvS : v ∈ S
    · exact (v.isPlaceOver_placeOver.artinAt_trivial_iff_decompGroup_le χ).2 (h_decomp v hvS) _
    · have hvT : v ∉ T := fun h ↦ hv ⟨⟨v, h⟩, rfl⟩
      have h_ord : (v.valuation K (x : K)).log = 0 := by
        have h0 := h_div v hvS
        rw [Finset.sum_eq_zero] at h0
        · exact neg_eq_zero.1 h0
        · intro j hj
          exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ j, (Finset.mem_filter.1 hj).2⟩) hvT
      rw [v.isPlaceOver_placeOver.abelianLift_artinAt_of_inertiaGroup_le_ker χ (h_inertia v hvS)
        (hφ v) x, h_ord, zero_smul, ofAdd_zero]
  calc ∑ j, θ j • χ.val (s j) = ∑ j, θ j • χ.val (φ (w j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [val_frob_eq_of_isPlaceOver (hA j) (w j).isPlaceOver_placeOver
          (inertiaGroup_le_ker_of_isPlaceOver (w j).isPlaceOver_placeOver (hA j)
            (h_inertia _ (hw j))) (hs j) (hφ (w j))]
    _ = ∑ v ∈ T, ∑ j with w j = v, θ j • χ.val (φ (w j)) :=
        (Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_image_of_mem w (Finset.mem_univ j))
          _).symm
    _ = ∑ v ∈ T, -(v.valuation K (x : K)).log • χ.val (φ v) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [h_div v (hT v hv), Finset.sum_smul]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
    _ = ∑ v : T, -((v : FinPlace K).valuation K (x : K)).log • χ.val (φ v) :=
        (Finset.sum_coe_sort T _).symm
    _ = 0 := h_law

/-! ### Cyclotomic layer field, Brumer–Stark statement, and dyadic annihilation on `layerTwistedHoms` -/

/-- `layerKer ℓ E b` is an open subgroup of `Gal(Ω/E)`. -/
instance isOpen_layerKer {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [Algebra E New.Ω] (b : ℕ) :
    Fact (IsOpen (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E))) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  exact New.isOpen_ker_cyclotomicCharMod (Γ := Gal(New.Ω / E)) (N := ℓ ^ b)

/-- The finite cyclotomic layer field `H_b = E(μ_{ℓ^b})`, fixed field of `layerKer ℓ E b`. -/
abbrev layerField (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [Algebra E New.Ω] (b : ℕ) : IntermediateField E New.Ω :=
  New.fixedFieldOf (New.OddPart.layerKer ℓ E b)

/-- The translated place `g • A` (`ε = false`) or `conjPlace (g • A)` (`ε = true`). -/
def twistPlace {E : Type} [Field E] [Algebra E New.Ω] (g : Gal(New.Ω / E)) (ε : Bool)
    (A : New.ClosurePlace) : New.ClosurePlace :=
  bif ε then New.conjPlace (g • A) else g • A

/-- The conjugate `g * x * g⁻¹` (`ε = false`) or `conjGal (g * x * g⁻¹)` (`ε = true`). -/
def twistConj {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (g : Gal(New.Ω / E)) (ε : Bool) (x : Gal(New.Ω / E)) : Gal(New.Ω / E) :=
  bif ε then New.conjGal (g * x * g⁻¹) else g * x * g⁻¹

private lemma twistConj_mem_layerKer {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [NumberField E] [IsCMField E] [Algebra E New.Ω] {x : Gal(New.Ω / E)}
    (hx : x ∈ New.OddPart.layerKer ℓ E b) (g : Gal(New.Ω / E)) (ε : Bool) :
    twistConj g ε x ∈ New.OddPart.layerKer ℓ E b := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  have hgx : g * x * g⁻¹ ∈ New.OddPart.layerKer ℓ E b := by
    change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g * x * g⁻¹) = 1
    have hx' : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) x = 1 := hx
    simp [map_mul, map_inv, hx']
  cases ε
  · exact hgx
  · change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (New.conjGal (g * x * g⁻¹)) = 1
    have hgx' : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g * x * g⁻¹) = 1 := hgx
    rw [New.cyclotomicCharMod_prime_pow_eq] at hgx' ⊢
    simpa using hgx'

private lemma isFrob_twistConj {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    {A : New.ClosurePlace} {q : ℕ} {x : Gal(New.Ω / E)} (h : New.IsFrob A q x)
    (g : Gal(New.Ω / E)) (ε : Bool) : New.IsFrob (twistPlace g ε A) q (twistConj g ε x) := by
  cases ε
  · exact h.conj g
  · exact (h.conj g).conjPlace_conjGal

private lemma exists_isFrob_of_twistPlace {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [NumberField E] [IsCMField E] [Algebra E New.Ω] {A : New.ClosurePlace} {q : ℕ}
    {g : Gal(New.Ω / E)} {ε : Bool} {y : Gal(New.Ω / E)}
    (hy : y ∈ New.OddPart.layerKer ℓ E b) (h : New.IsFrob (twistPlace g ε A) q y) :
    ∃ x ∈ New.OddPart.layerKer ℓ E b, New.IsFrob A q x := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  cases ε
  · refine ⟨g⁻¹ * y * g⁻¹⁻¹, twistConj_mem_layerKer hy g⁻¹ false, ?_⟩
    have h1 := New.IsFrob.conj h g⁻¹
    rwa [twistPlace, Bool.cond_false, inv_smul_smul] at h1
  · have h0 : New.IsFrob (g • A) q (New.conjGal y) := by
      have h2 := h.conjPlace_conjGal
      rwa [twistPlace, Bool.cond_true, New.conjPlace_conjPlace] at h2
    have hcy : New.conjGal y ∈ New.OddPart.layerKer ℓ E b := by
      simpa [twistConj] using twistConj_mem_layerKer hy 1 true
    refine ⟨g⁻¹ * New.conjGal y * g⁻¹⁻¹, twistConj_mem_layerKer hcy g⁻¹ false, ?_⟩
    have h1 := New.IsFrob.conj h0 g⁻¹
    rwa [inv_smul_smul] at h1

private lemma twistPlace_natCast_lt_one_iff {E : Type} [Field E] [Algebra E New.Ω]
    (g : Gal(New.Ω / E)) (ε : Bool) (A : New.ClosurePlace) (m : ℕ) :
    (twistPlace g ε A).valuation (m : New.Ω) < 1 ↔ A.valuation (m : New.Ω) < 1 := by
  have h1 : (g • A).valuation (m : New.Ω) < 1 ↔ A.valuation (m : New.Ω) < 1 := by
    have h2 := New.smul_apply_smul_lt_one_iff (A := A) g (x := (m : New.Ω))
    rwa [AlgEquiv.smul_def, map_natCast] at h2
  cases ε
  · exact h1
  · rw [twistPlace, Bool.cond_true, New.conjPlace, New.comap_apply_lt_one_iff, map_natCast]
    exact h1

private lemma conjPlace_smul {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (k : Gal(New.Ω / E)) (B : New.ClosurePlace) :
    New.conjPlace (k • B) = New.conjGal k • New.conjPlace B := by
  ext x
  rw [New.conjPlace, ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, New.conjPlace, ValuationSubring.mem_comap,
    ← map_inv, New.cmConj_conjGal_smul]

private lemma isPlaceOver_twistPlace_of_layerClass_eq {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type}
    [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] {g g' : Gal(New.Ω / E)}
    {ε ε' : Bool} (h : layerClass ℓ E b g ε = layerClass ℓ E b g' ε') {A : New.ClosurePlace}
    {u : FinPlace (layerField ℓ E b)} (hu : New.IsPlaceOver (twistPlace g ε A) u) :
    New.IsPlaceOver (twistPlace g' ε' A) u := by
  obtain ⟨rfl, h_mem⟩ := layerClass_eq_iff.1 h
  have h_eq : twistPlace g' ε A = twistConj g ε (g⁻¹ * g') • twistPlace g ε A := by
    have h1 : g' • A = (g * (g⁻¹ * g') * g⁻¹) • (g • A) := by
      rw [← mul_smul]; congr 1; group
    cases ε
    · exact h1
    · change New.conjPlace (g' • A) = New.conjGal (g * (g⁻¹ * g') * g⁻¹) • New.conjPlace (g • A)
      rw [h1, conjPlace_smul]
  rw [h_eq]
  intro x
  have hk : twistConj g ε (g⁻¹ * g') ∈ New.OddPart.layerKer ℓ E b :=
    twistConj_mem_layerKer h_mem g ε
  have h1 := New.smul_apply_smul_lt_one_iff (A := twistPlace g ε A) (twistConj g ε (g⁻¹ * g'))
    (x := algebraMap (layerField ℓ E b) New.Ω (x : layerField ℓ E b))
  have h_fix : twistConj g ε (g⁻¹ * g') •
      algebraMap (layerField ℓ E b) New.Ω (x : layerField ℓ E b) =
      algebraMap (layerField ℓ E b) New.Ω (x : layerField ℓ E b) :=
    (x : layerField ℓ E b).2 ⟨_, hk⟩
  rw [h_fix] at h1
  exact h1.trans (hu x)

open Classical in
/-- **The Brumer–Stark statement for `E(μ_{ℓ^b}) / E⁺`** (Dasgupta–Kakde–Silliman–Wang over `ℤ`
at `ℓ = 2`, arXiv:2310.16399; needed **strictly at `ℓ = 2` only** after M2 Reduction 1). -/
def BrumerStarkStatement (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ) : Prop :=
  ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
  ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
    (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
    (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
    (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
  ∀ z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ, (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
    ∃ θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ,
      (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) ∧
      ∀ (A : New.ClosurePlace) (𝔭 : FinPlace (maximalRealSubfield E)), New.IsPlaceOver A 𝔭 →
        η 𝔭.asIdeal ≠ 0 → 𝔭 ≠ 𝔮 →
        (∃ σ ∈ New.OddPart.layerKer ℓ E b, New.IsFrob A 𝔭.q σ) →
        ∃ x : (layerField ℓ E b)ˣ, ∀ u : FinPlace (layerField ℓ E b),
          -((u.valuation (layerField ℓ E b) (x : layerField ℓ E b)).log) =
            ∑ p with (∃ (g : Gal(New.Ω / E)) (ε : Bool),
              layerClass ℓ E b g ε = p⁻¹ ∧ New.IsPlaceOver (twistPlace g ε A) u), θ p

private lemma toZModPow_cyclotomicChar_inv_of_layerClass {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type}
    [Field E] [Algebra E New.Ω] {g : Gal(New.Ω / E)} {ε : Bool} {p : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (h : layerClass ℓ E b g ε = p⁻¹) :
    PadicInt.toZModPow b (((New.cyclotomicChar New.Ω ℓ g)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
        ((((p.2 : ℤˣ) : ℤ) * ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) : ℤ) :
          ZMod (ℓ ^ b)) ∧
      (bif ε then (-1 : ℤ) else 1) = ((p.2 : ℤˣ) : ℤ) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  have hc : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g =
      Units.map (PadicInt.toZModPow b).toMonoidHom (New.cyclotomicChar New.Ω ℓ g) := by
    rw [New.cyclotomicCharMod_prime_pow_eq]; rfl
  have h_inv : PadicInt.toZModPow b (((New.cyclotomicChar New.Ω ℓ g)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
      (((New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g)⁻¹ : (ZMod (ℓ ^ b))ˣ) :
        ZMod (ℓ ^ b)) := by
    rw [hc, (map_inv (Units.map (PadicInt.toZModPow (p := ℓ) b).toMonoidHom)
      (New.cyclotomicChar New.Ω ℓ g)).symm]
    rfl
  have h1 : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g *
      (bif ε then -1 else 1) = p.1⁻¹ := congrArg Prod.fst h
  have h2 : (bif ε then (-1 : ℤˣ) else 1) = p.2⁻¹ := congrArg Prod.snd h
  rw [h_inv]
  cases ε
  · have h3 : p.2 = 1 := by simpa using h2.symm
    have h4 : (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g)⁻¹ = p.1 := by
      rw [Bool.cond_false, mul_one] at h1
      rw [h1, inv_inv]
    simp [h3, h4]
  · have h3 : p.2 = -1 := by
      have h5 : p.2⁻¹ = -1 := h2.symm
      rw [← inv_inv p.2, h5]; rfl
    have h4 : (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g)⁻¹ = -p.1 := by
      rw [Bool.cond_true] at h1
      have h5 : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g = -p.1⁻¹ := by
        rw [← h1, mul_neg, mul_one, neg_neg]
      rw [h5, neg_inv, inv_inv]
    simp [h3, h4]

private lemma cyclotomicInv_pow_smul_eq_zsmul {ℓ e ν b : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [NumberField E] [Algebra E New.Ω] {O : Type} [CommRing O] [New.PadicIntegerRing O ℓ] (hνb : ν ≤ b)
    {g : Gal(New.Ω / E)} {c : ℤ}
    (h : PadicInt.toZModPow b (((New.cyclotomicChar New.Ω ℓ g)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
      (c : ZMod (ℓ ^ b))) (m : Unit → New.QuotSpan ((ℓ : O) ^ ν)) :
    New.Selmer.cyclotomicInv ℓ E O g ^ e • m = (c ^ e : ℤ) • m := by
  set u : ℤ_[ℓ] := (((New.cyclotomicChar New.Ω ℓ g)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) with hu
  have h1 : (ℓ : ℤ_[ℓ]) ^ ν ∣ u - (c : ℤ_[ℓ]) := by
    have h2 : u - (c : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow (p := ℓ) b) := by
      rw [RingHom.mem_ker, map_sub, h, map_intCast, sub_self]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
    exact (pow_dvd_pow _ hνb).trans h2
  obtain ⟨t, ht⟩ : (ℓ : ℤ_[ℓ]) ^ ν ∣ u ^ e - (c : ℤ_[ℓ]) ^ e :=
    h1.trans (sub_dvd_pow_sub_pow u (c : ℤ_[ℓ]) e)
  have h3 : New.Selmer.cyclotomicInv ℓ E O g = algebraMap ℤ_[ℓ] O u := by
    simp [New.Selmer.cyclotomicInv, hu]
  have h4 : New.Selmer.cyclotomicInv ℓ E O g ^ e =
      ((c ^ e : ℤ) : O) + (ℓ : O) ^ ν * algebraMap ℤ_[ℓ] O t := by
    rw [h3, ← map_pow, eq_add_of_sub_eq' ht]
    simp only [map_add, map_mul, map_pow, map_intCast, map_natCast, Int.cast_pow]
  rw [h4, add_smul, Int.cast_smul_eq_zsmul]
  have h_zero : ((ℓ : O) ^ ν * algebraMap ℤ_[ℓ] O t) • m = 0 :=
    funext fun u ↦ New.smul_quot_eq_zero_of_dvd (dvd_mul_right _ _) (m u)
  rw [h_zero, add_zero]

private lemma zsmul_eq_zero_of_padicValInt_le {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {B : Type*}
    [AddCommGroup B] (hB : ∀ b : B, ((p : ℤ) ^ n) • b = 0) {s Y : ℤ} (hs : s ≠ 0)
    (h_val : padicValInt p s ≤ padicValInt p Y) {b : B} (hb : s • b = 0) : Y • b = 0 := by
  obtain ⟨j, -, hj⟩ : ∃ j ≤ n, Int.gcd s ((p : ℤ) ^ n) = p ^ j := by
    refine (Nat.dvd_prime_pow hp.out).1 (Int.natCast_dvd_natCast.1 ?_)
    simpa using Int.gcd_dvd_right s ((p : ℤ) ^ n)
  have h_gcd : ((p : ℤ) ^ j) =
      s * Int.gcdA s ((p : ℤ) ^ n) + (p : ℤ) ^ n * Int.gcdB s ((p : ℤ) ^ n) := by
    rw [← Int.gcd_eq_gcd_ab, hj]; simp
  have h_kill : ((p : ℤ) ^ j) • b = 0 := by
    rw [h_gcd, add_smul, mul_comm s, mul_smul, hb, smul_zero, mul_comm ((p : ℤ) ^ n), mul_smul, hB,
      smul_zero, add_zero]
  have hj_dvd : ((p : ℤ) ^ j) ∣ s := by
    have h := Int.gcd_dvd_left s ((p : ℤ) ^ n)
    rwa [hj, Nat.cast_pow] at h
  have hj_le : j ≤ padicValInt p s := ((padicValInt_dvd_iff j s).1 hj_dvd).resolve_left hs
  obtain ⟨Y', hY'⟩ : ((p : ℤ) ^ j) ∣ Y := by
    by_cases hY : Y = 0
    · exact ⟨0, by simp [hY]⟩
    · exact (pow_dvd_pow _ (hj_le.trans h_val)).trans (padicValInt_dvd Y)
  rw [hY', mul_comm, mul_smul, h_kill, smul_zero]

/-! ### GoldbachResearch PR `#1501` (`dyadic-mainroute-check.md` §10, eqs. (11)–(14)):
Restricted dyadic localized annihilation repair bypassing defective printed Prop. 4.7 & Prop. L

Note: the older direct `BrumerStarkStatement` drivers `exists_theta_and_zsmul_eq_zero_of_brumerStark`
and `exists_nsmul_eq_zero_of_brumerStark_deligneRibet` are strictly superseded by
`localizedAnnihilation_of_brumerStark` + `exists_theta_and_zsmul_eq_zero_of_localizedAnnihilation` +
`exists_nsmul_eq_zero_of_localizedAnnihilation_deligneRibet` below. -/

/-- **Unramifiedness of `E / E⁺` away from `2` when `i ∈ E` (`dyadic-mainroute-check.md` §3 & §10
eq. (11)):** for every CM field `E` with `[New.HasPrimitiveRoot5040 E]` (in particular every stage
`P.E s`), `E = E⁺(i)` (`disc(X^2 + 1) = -4`), so no finite place `w` of `E` with `2 ∉ w` ramifies
over `E⁺`. This certifies DKSW assumptions `(A1)` and `(A5)` unconditionally for
`Σ = S_∞ ∪ {all dyadic places of E⁺}` and `Σ' = {𝔮}` (`t = 0`). -/
theorem not_ramified_of_not_dvd_two_of_hasPrimitiveRoot5040 {E : Type} [Field E] [NumberField E]
    [IsCMField E] [New.HasPrimitiveRoot5040 E] (w : FinPlace E)
    (hw2 : (2 : 𝓞 E) ∉ w.asIdeal) :
    ¬(star w = w ∧ w.q = (w.below (maximalRealSubfield E)).q) := by
  classical
  rintro ⟨h_star, h_q⟩
  obtain ⟨i, hi_sq, hi_star⟩ := New.HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
  let v := w.below (maximalRealSubfield E)
  let _ : Field (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let _ : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let _ : Fintype (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal) := Fintype.ofFinite _
  let _ : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
  let f : 𝓞 (maximalRealSubfield E) ⧸ v.asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
    Ideal.Quotient.lift v.asIdeal
      ((Ideal.Quotient.mk w.asIdeal).comp (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E)))
      fun a ha ↦ (Ideal.Quotient.eq_zero_iff_mem).2 ha
  have h_card : Fintype.card (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal) =
      Fintype.card (𝓞 E ⧸ w.asIdeal) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
      ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.absNorm_apply]
    exact h_q.symm
  have h_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, h_card⟩ |>.2
  obtain ⟨a_bar, ha_bar⟩ := h_surj (Ideal.Quotient.mk w.asIdeal i)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a_bar
  have h_sub_mem : i - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a ∈ w.asIdeal := by
    have h_eq : Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) =
        Ideal.Quotient.mk w.asIdeal i := ha_bar
    exact (Ideal.Quotient.eq_zero_iff_mem).1 (by rw [map_sub, h_eq, sub_self])
  have h_star_a : star (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) =
      algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a :=
    Subtype.ext (New.mem_maximalRealSubfield_iff_star_eq.1 (a : maximalRealSubfield E).2)
  have h_sub_star : -i - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a ∈ w.asIdeal := by
    have h1 : star (i - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) ∈ (star w).asIdeal :=
      New.mem_star_place.2 (by rwa [star_star])
    rw [h_star, star_sub, hi_star, h_star_a] at h1
    exact h1
  have h_2i : (2 : 𝓞 E) * i ∈ w.asIdeal := by
    have h := Ideal.sub_mem w.asIdeal h_sub_mem h_sub_star
    have h_alg : (i - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) -
        (-i - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) = (2 : 𝓞 E) * i := by ring
    rwa [h_alg] at h
  have h_2 : (2 : 𝓞 E) ∈ w.asIdeal := by
    have h := Ideal.mul_mem_right (-i) w.asIdeal h_2i
    have h_alg : (2 : 𝓞 E) * i * -i = (2 : 𝓞 E) := by
      calc (2 : 𝓞 E) * i * -i = -((2 : 𝓞 E) * (i * i)) := by ring
        _ = -((2 : 𝓞 E) * -1) := by rw [hi_sq]
        _ = (2 : 𝓞 E) := by ring
    rwa [h_alg] at h
  exact hw2 h_2

/-- **Exact dyadic depletion set (`dyadic-mainroute-check.md` §10 eq. (11)):** when
`[New.HasPrimitiveRoot5040 E]` (in particular for every `P.E s`), any dyadic relative symbol
`η` (`IsRelSymbol 2 E η`) vanishes at a finite place `v` of `E⁺` if and only if `v ∣ 2` — i.e.,
`S = S_∞ ∪ {all dyadic places of E⁺}` with ZERO odd ramified places. -/
theorem isRelSymbol_two_eq_zero_iff_dvd_two {E : Type} [Field E] [NumberField E]
    [IsCMField E] [New.HasPrimitiveRoot5040 E]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol 2 E η)
    (v : FinPlace (maximalRealSubfield E)) :
    η v.asIdeal = 0 ↔ (2 : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal := by
  refine ⟨fun h0 ↦ ?_, hη.apply_of_dvd v⟩
  by_contra hv2
  obtain ⟨w, hw⟩ : ∃ w : FinPlace E, w.below (maximalRealSubfield E) = v :=
    FinPlace.comap_surjective _ v
  have hw2 : (2 : 𝓞 E) ∉ w.asIdeal := fun h2 ↦ hv2 (by
    rw [← hw]; change algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) 2 ∈ w.asIdeal
    rw [map_ofNat]; exact h2)
  have h_unram := not_ramified_of_not_dvd_two_of_hasPrimitiveRoot5040 w hw2
  by_cases h_st : star w = w
  · have h_q : w.q ≠ (w.below (maximalRealSubfield E)).q := fun hq ↦ h_unram ⟨h_st, hq⟩
    have h_neg := hη.apply_of_inert w (hw.symm ▸ hv2) h_st h_q
    rw [hw, h0] at h_neg
    exact absurd h_neg (by decide)
  · have h_one := hη.apply_of_split w (hw.symm ▸ hv2) h_st
    rw [hw, h0] at h_one
    exact absurd h_one (by decide)

/-- The vanishing set in `Gal(Ω/E)` for the `ℓ`-localized class group `Cl(𝓞_{H_b}[1/ℓ])`:
inertia groups at all finite places away from `ℓ` together with full decomposition groups at all
places above `ℓ` (`A.valuation ℓ < 1`). Characters in `layerCharsMinus` vanishing on
`splitInertia ℓ E` are literally `Hom(Cl(𝓞_{H_b}[1/ℓ])_{ℓ,-}, O / ℓ^B)`
(at `ℓ = 2`, `dyadic-mainroute-check.md` §10 eq. (14)). -/
def splitInertia (ℓ : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] :
    Set Gal(New.Ω / E) :=
  New.inertiaAbove (New.placesDividing E ℓ)ᶜ ∪
    ⋃ (A : New.ClosurePlace) (_ : A.valuation (ℓ : New.Ω) < 1),
      (New.decompGroup Gal(New.Ω / E) A : Set Gal(New.Ω / E))

lemma splitInertia_star (ℓ : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
    [Algebra E New.Ω] (x : Gal(New.Ω / E)) (hx : x ∈ splitInertia ℓ E) :
    New.conjGal x ∈ splitInertia ℓ E := by
  rcases hx with ⟨w, hw, A, hA, hxA⟩ | h_dec
  · left
    have hw_star : star w ∉ New.placesDividing E ℓ := by
      intro hℓ
      refine hw ?_
      change (ℓ : 𝓞 E) ∈ w.asIdeal
      have hℓ' : (ℓ : 𝓞 E) ∈ (star w).asIdeal := hℓ
      have hℓs := (New.mem_star_place (w := w)).1 hℓ'
      simpa using hℓs
    exact ⟨star w, hw_star, New.conjPlace A, hA.conjPlace_star, New.conjGal_mem_inertiaGroup_iff.2 hxA⟩
  · right
    simp only [Set.mem_iUnion] at h_dec ⊢
    obtain ⟨A, hAℓ, hxA⟩ := h_dec
    refine ⟨New.conjPlace A, ?_, ?_⟩
    · rw [New.conjPlace, New.comap_apply_lt_one_iff, map_natCast]
      exact hAℓ
    · change New.conjGal x • New.conjPlace A = New.conjPlace A
      rw [← conjPlace_smul]
      exact congrArg New.conjPlace hxA

/-- For `p ∈ (ℤ/ℓ^b)ˣ × {±1}` and `φ ∈ layerCharsMinus` (on `I`), the contragredient action of
`σ⁻¹` (where `layerClass ℓ E b g ε = p⁻¹`) on `φ`, sending `x ↦ φ (twistConj g ε x)` if such
`(g, ε)` exists, and `0` otherwise. Well-defined independent of the choice of lift `(g, ε)` since
`layerKer ℓ E b` acts trivially on `layerChars` by conjugation. -/
def layerClassInvAct {ℓ b B : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {I : Set Gal(New.Ω / E)}
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star)
    (x : New.OddPart.layerKer ℓ E b) : Unit → New.QuotSpan ((ℓ : O) ^ B) := by
  classical
  exact if h : ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b g ε = p⁻¹ then
    φ.1.1 ⟨twistConj h.choose h.choose_spec.choose x.1,
      twistConj_mem_layerKer x.2 h.choose h.choose_spec.choose⟩
  else 0

private lemma layerChars_apply_conj_ker {ℓ b B : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [Algebra E New.Ω] {O : Type} [CommRing O] {I : Set Gal(New.Ω / E)}
    (φ : New.OddPart.layerChars ℓ E O b B I) (k w : New.OddPart.layerKer ℓ E b) :
    φ.1 (k * w * k⁻¹) = φ.1 w := by
  obtain ⟨-, h2, -⟩ := φ.2
  have h1 : φ.1 1 = 0 := by have h := h2 1 1; rw [mul_one] at h; simpa using h
  have h_inv : φ.1 k⁻¹ = -φ.1 k := by
    have h := h2 k k⁻¹; rw [mul_inv_cancel, h1] at h; exact eq_neg_of_add_eq_zero_right h.symm
  rw [h2, h2, h_inv]; abel

/-- `layerClassInvAct` evaluates to `φ (twistConj g ε x)` for ANY lift `(g, ε)` with
`layerClass ℓ E b g ε = p⁻¹`. -/
lemma layerClassInvAct_eq {ℓ b B : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] {O : Type} [CommRing O] {I : Set Gal(New.Ω / E)}
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) {p : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    {g : Gal(New.Ω / E)} {ε : Bool} (h : layerClass ℓ E b g ε = p⁻¹)
    (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star)
    (x : New.OddPart.layerKer ℓ E b) :
    layerClassInvAct hI_star p φ x =
      φ.1.1 ⟨twistConj g ε x.1, twistConj_mem_layerKer x.2 g ε⟩ := by
  classical
  have hex : ∃ (g' : Gal(New.Ω / E)) (ε' : Bool), layerClass ℓ E b g' ε' = p⁻¹ := ⟨g, ε, h⟩
  simp only [layerClassInvAct, dite_eq_left hex]
  set g' := hex.choose
  set ε' := hex.choose_spec.choose
  have h' : layerClass ℓ E b g' ε' = p⁻¹ := hex.choose_spec.choose_spec
  obtain ⟨hε, hk⟩ := layerClass_eq_iff.1 (h.trans h'.symm)
  have hε' : ε' = ε := hε.symm
  let k' : New.OddPart.layerKer ℓ E b :=
    ⟨twistConj g ε (g⁻¹ * g'), twistConj_mem_layerKer hk g ε⟩
  let w : New.OddPart.layerKer ℓ E b := ⟨twistConj g ε x.1, twistConj_mem_layerKer x.2 g ε⟩
  have h_eq : (⟨twistConj g' ε' x.1, twistConj_mem_layerKer x.2 g' ε'⟩ :
      New.OddPart.layerKer ℓ E b) = k' * w * k'⁻¹ := by
    refine Subtype.ext ?_
    simp only [hε', k', w, Subgroup.coe_mul, InvMemClass.coe_inv]
    cases ε
    · simp only [twistConj, Bool.cond_false]
      group
    · simp only [twistConj, Bool.cond_true]
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1; group
  rw [h_eq, layerChars_apply_conj_ker]

/-- **Repaired localized minus-class annihilation statement (`GoldbachResearch` PR `#1501`,
`dyadic-mainroute-check.md` §10 eq. (14) at `ℓ = 2`, generalized to arbitrary prime `ℓ`):**
stated **verbatim over `ℤ_[ℓ]`** on the exact localized minus-class Pontryagin dual
`Hom(Cl(𝓞_{H_b}[1/ℓ])_{ℓ,-}, ℤ_ℓ / ℓ^B)` (`layerCharsMinus` on `splitInertia ℓ E`).

At `ℓ = 2`, this is **strictly weaker** than `BrumerStarkStatement 2 E b` (DKSW Theorem 1.1,
proved by `localizedAnnihilation_of_brumerStark`), AND follows directly from DKSW Theorem 1.2 under
`(A)` with `Σ = S_∞ ∪ S_2`, `Σ' = {𝔮}`, `t = 0` (eqs. (11)–(13), certified by
`not_ramified_of_not_dvd_two_of_hasPrimitiveRoot5040`) via the valid under-`(A)` Ritter–Weiss
injection `Cl_Σ^{Σ'}(H_b)_{2,-} ↪ ∇_Σ^{Σ'}(H_b)_{2,-}` — completely bypassing the defective
printed non-`(A)` case of Proposition 4.7 and Proposition L. Base change from `ℤ_[ℓ]` to any
finite free `[New.PadicIntegerRing O ℓ]` is proved unconditionally below. -/
def LocalizedAnnihilationStatement (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ) : Prop :=
  ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
  ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
    (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
    (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
    (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
  ∀ z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ, (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
    ∃ θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ,
      (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) ∧
      ∀ (B : ℕ) (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
          (splitInertia_star ℓ E)) (x : New.OddPart.layerKer ℓ E b),
        ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p • layerClassInvAct (splitInertia_star ℓ E) p φ x = 0

/-- **Strict weakening:** `BrumerStarkStatement ℓ E b` unconditionally implies
`LocalizedAnnihilationStatement ℓ E b` (`dyadic-mainroute-check.md` §10 eq. (14) at `ℓ = 2`)
via Artin's law on principal divisors and Chebotarev. -/
theorem localizedAnnihilation_of_brumerStark {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type} [Field E]
    [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (hBS : BrumerStarkStatement ℓ E b) :
    LocalizedAnnihilationStatement ℓ E b := by
  classical
  intro η hη 𝔮 q₀ hq₁ hq₂ hq_char z₀ hz₀
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  have : NeZero 𝔮.q := ⟨𝔮.q_ne_zero⟩
  obtain ⟨θ, hθ, h_div⟩ := hBS η hη 𝔮 q₀ hq₁ hq₂ hq_char z₀ hz₀
  have hθ0 := theta_eq_zero_of_not_exists_layerClass hη hq₁ hq₂ hz₀ hθ
  refine ⟨θ, hθ, fun B φ y ↦ ?_⟩
  obtain ⟨hφ_lc, hφ_add, hφ_van⟩ := φ.1.2
  let J : Type := {p : (ZMod (ℓ ^ b))ˣ × ℤˣ // ∃ (g : Gal(New.Ω / E)) (ε : Bool),
    layerClass ℓ E b g ε = p⁻¹}
  choose gJ εJ hJ using fun j : J ↦ j.2
  -- Pick a split prime `vE` of `E` whose Frobenius `σ ∈ layerKer ℓ E b` matches `φ (twistConj ...)`
  -- at all finitely many `j : J` simultaneously.
  let S : Set (FinPlace E) :=
    ({w : FinPlace E | (ℓ : 𝓞 E) ∈ w.asIdeal} ∪ {w : FinPlace E | ((𝔮.q : ℕ) : 𝓞 E) ∈ w.asIdeal}) ∪
      {w : FinPlace E | star w = w ∧ w.q = (w.below (maximalRealSubfield E)).q}
  have hS : S.Finite :=
    (((New.finite_natCast_mem (K := E) ℓ).union (New.finite_natCast_mem (K := E) 𝔮.q)).union
      finite_ramified_over_real)
  have h_open_layer : IsOpen (New.OddPart.layerKer ℓ E b : Set Gal(New.Ω / E)) :=
    (isOpen_layerKer (ℓ := ℓ) (E := E) b).out
  have h_cont_tc (j : J) : Continuous (fun x : New.OddPart.layerKer ℓ E b ↦
      (⟨twistConj (gJ j) (εJ j) x.1, twistConj_mem_layerKer x.2 (gJ j) (εJ j)⟩ :
        New.OddPart.layerKer ℓ E b)) := by
    refine Continuous.subtype_mk ?_ _
    cases εJ j
    · exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    · exact New.continuous_conjGal.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have h_open_fib : IsOpen {x : Gal(New.Ω / E) | ∃ hx : x ∈ New.OddPart.layerKer ℓ E b,
      ∀ j : J, φ.1.1 ⟨twistConj (gJ j) (εJ j) x, twistConj_mem_layerKer hx (gJ j) (εJ j)⟩ =
        φ.1.1 ⟨twistConj (gJ j) (εJ j) y.1, twistConj_mem_layerKer y.2 (gJ j) (εJ j)⟩} := by
    let U : Set (New.OddPart.layerKer ℓ E b) :=
      ⋂ j : J, (fun x : New.OddPart.layerKer ℓ E b ↦
        φ.1.1 ⟨twistConj (gJ j) (εJ j) x.1, twistConj_mem_layerKer x.2 (gJ j) (εJ j)⟩) ⁻¹'
          {φ.1.1 ⟨twistConj (gJ j) (εJ j) y.1, twistConj_mem_layerKer y.2 (gJ j) (εJ j)⟩}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun j ↦
      (hφ_lc.comp_continuous (h_cont_tc j)).isOpen_fiber _
    have h_eq : {x : Gal(New.Ω / E) | ∃ hx : x ∈ New.OddPart.layerKer ℓ E b,
        ∀ j : J, φ.1.1 ⟨twistConj (gJ j) (εJ j) x, twistConj_mem_layerKer hx (gJ j) (εJ j)⟩ =
          φ.1.1 ⟨twistConj (gJ j) (εJ j) y.1, twistConj_mem_layerKer y.2 (gJ j) (εJ j)⟩} =
        Subtype.val '' U := by
      ext x; simp [U]
    rw [h_eq]
    exact h_open_layer.isOpenMap_subtype_val _ hU_open
  obtain ⟨vE, hvE, hvE_prime, A, hA, σ, ⟨hσ_mem, hσ_eq⟩, hσ_frob, -⟩ :=
    New.chebotarev h_open_fib ⟨y.1, y.2, fun _ ↦ rfl⟩ hS
  have hAl : ¬A.valuation (ℓ : New.Ω) < 1 := fun h ↦
    hvE (Or.inl (Or.inl (hA.valuation_natCast_lt_one_iff.1 h)))
  obtain ⟨v, hv, -⟩ := hA.exists_above (L := layerField ℓ E b)
  have hv_q : v.q = vE.q := by
    refine le_antisymm ?_ ?_
    · exact q_le_of_isFrob_gal (Γ := New.OddPart.layerKer ℓ E b) hv vE.one_lt_q
        (σ := ⟨σ, hσ_mem⟩) (fun x ↦ x.2 ⟨σ, hσ_mem⟩) hσ_frob
    · obtain ⟨F', hF'⟩ : ∃ F' : New.OddPart.layerKer ℓ E b, New.IsFrob A v.q F' :=
        hv.exists_isFrob (New.OddPart.layerKer ℓ E b)
      exact q_le_of_isFrob_gal (Γ := Gal(New.Ω / E)) hA v.one_lt_q (σ := (F' : Gal(New.Ω / E)))
        (fun x ↦ (F' : Gal(New.Ω / E)).commutes x) hF'
  have hvl : (ℓ : 𝓞 E) ∉ vE.asIdeal := fun h ↦ hvE (Or.inl (Or.inl h))
  have hv_ram : ¬(star vE = vE ∧ vE.q = (vE.below (maximalRealSubfield E)).q) := fun h ↦
    hvE (Or.inr h)
  obtain ⟨f_in, hf_in⟩ : ∃ f_in : ℕ, (vE.below (maximalRealSubfield E)).q ^ f_in = vE.q :=
    ⟨_, (vE.below (maximalRealSubfield E)).asIdeal.absNorm_pow_inertiaDeg vE.asIdeal⟩
  have hq_below : (vE.below (maximalRealSubfield E)).q = vE.q :=
    ((Nat.Prime.pow_eq_iff hvE_prime).1 hf_in).1
  have h_below_iff (m : ℕ) : (m : 𝓞 (maximalRealSubfield E)) ∈
      (vE.below (maximalRealSubfield E)).asIdeal ↔ (m : 𝓞 E) ∈ vE.asIdeal := by
    rw [FinPlace.below, FinPlace.mem_comap, map_natCast]
  have hη1 : η (vE.below (maximalRealSubfield E)).asIdeal = 1 :=
    hη.apply_of_split vE ((h_below_iff ℓ).not.2 hvl) fun h ↦ hv_ram ⟨h, hq_below.symm⟩
  have h_ne_𝔮 : vE.below (maximalRealSubfield E) ≠ 𝔮 := by
    intro h_eq
    refine hvE (Or.inl (Or.inr ((h_below_iff 𝔮.q).1 ?_)))
    rw [h_eq]; exact Ideal.absNorm_mem 𝔮.asIdeal
  obtain ⟨x, hx⟩ := h_div A (vE.below (maximalRealSubfield E)) hA.isPlaceOver_below
    (by rw [hη1]; exact one_ne_zero) h_ne_𝔮 ⟨σ, hσ_mem, hq_below ▸ hσ_frob⟩
  have h_artin_sum :
      ∑ j : J, θ j.1 • φ.1.1 ⟨twistConj (gJ j) (εJ j) σ,
        twistConj_mem_layerKer hσ_mem (gJ j) (εJ j)⟩ = 0 := by
    have : IsTotallyComplex (layerField ℓ E b) := isTotallyComplex_of_algebra E (layerField ℓ E b)
    have h_ex_w (j : J) : ∃ w : FinPlace (layerField ℓ E b),
        New.IsPlaceOver (twistPlace (gJ j) (εJ j) A) w := by
      have h_lt : (twistPlace (gJ j) (εJ j) A).valuation ((v.q : ℕ) : New.Ω) < 1 :=
        (twistPlace_natCast_lt_one_iff (gJ j) (εJ j) A v.q).2 hv.valuation_q_lt_one
      exact New.exists_isPlaceOver_of_val_ne_one (layerField ℓ E b)
        (Nat.cast_ne_zero.2 v.q_ne_zero) h_lt.ne
    choose w hw using h_ex_w
    have hq_w (j : J) : (w j).q = v.q := by
      refine le_antisymm ?_ ?_
      · exact q_le_of_isFrob_gal (Γ := New.OddPart.layerKer ℓ E b) (hw j) v.one_lt_q
          (σ := ⟨_, twistConj_mem_layerKer hσ_mem (gJ j) (εJ j)⟩)
          (fun z ↦ z.2 ⟨_, twistConj_mem_layerKer hσ_mem (gJ j) (εJ j)⟩)
          (isFrob_twistConj (hv_q ▸ hσ_frob) (gJ j) (εJ j))
      · obtain ⟨F', hF'⟩ : ∃ F' : New.OddPart.layerKer ℓ E b,
            New.IsFrob (twistPlace (gJ j) (εJ j) A) (w j).q F' :=
          (hw j).exists_isFrob (New.OddPart.layerKer ℓ E b)
        obtain ⟨y', hy', hy'_frob⟩ := exists_isFrob_of_twistPlace F'.2 hF'
        exact q_le_of_isFrob_gal (Γ := New.OddPart.layerKer ℓ E b) hv (w j).one_lt_q
          (σ := ⟨y', hy'⟩) (fun z ↦ z.2 ⟨y', hy'⟩) hy'_frob
    refine New.QZ.eq_zero_of_forall_hom_eq_zero fun u ↦ ?_
    let χ : New.QZChar (New.OddPart.layerKer ℓ E b) :=
      ⟨fun h ↦ u (φ.1.1 h), (hφ_lc.comp u).continuous, fun h h' ↦ by simp [hφ_add]⟩
    have h_decomp : ∀ p ∈ New.placesDividing (layerField ℓ E b) ℓ,
        New.decompGroup (New.OddPart.layerKer ℓ E b) (New.placeOver p) ≤ New.QZChar.ker χ :=
      fun p hp h hh ↦ by
        rw [New.QZChar.mem_ker_iff]
        change u (φ.1.1 h) = 0
        have hmem : (h : Gal(New.Ω / E)) ∈ splitInertia ℓ E := Or.inr (Set.mem_iUnion.2
          ⟨New.placeOver p, Set.mem_iUnion.2
            ⟨p.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.2 hp, hh⟩⟩)
        rw [hφ_van h hmem, map_zero]
    have h_inertia : ∀ p ∉ New.placesDividing (layerField ℓ E b) ℓ,
        New.inertiaGroup (New.OddPart.layerKer ℓ E b) (New.placeOver p) ≤ New.QZChar.ker χ :=
      fun p hp h hh ↦ by
        rw [New.QZChar.mem_ker_iff]
        change u (φ.1.1 h) = 0
        have hp_over : New.IsPlaceOver (New.placeOver p) p := p.isPlaceOver_placeOver
        have hp_below : New.IsPlaceOver (New.placeOver p) (p.below E) := hp_over.isPlaceOver_below
        have hp_not : p.below E ∉ New.placesDividing E ℓ := fun h_mem ↦ hp
          (hp_over.valuation_natCast_lt_one_iff.1 (hp_below.valuation_natCast_lt_one_iff.2 h_mem))
        have hmem : (h : Gal(New.Ω / E)) ∈ splitInertia ℓ E :=
          Or.inl ⟨p.below E, hp_not, _, hp_below, hh⟩
        rw [hφ_van h hmem, map_zero]
    have h_off (j : J) : w j ∉ New.placesDividing (layerField ℓ E b) ℓ := fun h_in ↦
      hAl ((twistPlace_natCast_lt_one_iff (gJ j) (εJ j) A ℓ).1
        ((hw j).valuation_natCast_lt_one_iff.2 h_in))
    have h_div' : ∀ p ∉ New.placesDividing (layerField ℓ E b) ℓ,
        -((p.valuation (layerField ℓ E b) (x : layerField ℓ E b)).log) =
          ∑ j with w j = p, θ j.1 := fun p _ ↦ by
      rw [hx p]
      refine Finset.sum_bij_ne_zero (fun r hr _ ↦ (⟨r, ?_⟩ : J)) ?_ ?_ ?_ ?_
      · obtain ⟨g, ε, hg, -⟩ := (Finset.mem_filter.1 hr).2
        exact ⟨g, ε, hg⟩
      · intro r hr _
        obtain ⟨g, ε, hg, h_over⟩ := (Finset.mem_filter.1 hr).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hw ⟨r, g, ε, hg⟩).unique
            (isPlaceOver_twistPlace_of_layerClass_eq (hg.trans (hJ ⟨r, g, ε, hg⟩).symm) h_over)⟩
      · intro r₁ _ _ r₂ _ _ h_eq; exact congrArg Subtype.val h_eq
      · intro j hj _
        exact ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, gJ j, εJ j, hJ j,
          (Finset.mem_filter.1 hj).2 ▸ hw j⟩, ‹_›, rfl⟩
      · intro _ _ _; rfl
    have h_sum := sum_zsmul_frob_eq_zero_of_divisor (χ := χ)
      (S := New.placesDividing (layerField ℓ E b) ℓ)
      (fun c hc ↦ (hc.false_of_isTotallyComplex (K := layerField ℓ E b)).elim)
      h_decomp h_inertia (w := w) h_off (A := fun j ↦ twistPlace (gJ j) (εJ j) A) hw
      (s := fun j ↦ ⟨twistConj (gJ j) (εJ j) σ, twistConj_mem_layerKer hσ_mem (gJ j) (εJ j)⟩)
      (fun j ↦ by rw [hq_w j]; exact isFrob_twistConj (hv_q ▸ hσ_frob) (gJ j) (εJ j))
      (θ := fun j ↦ θ j.1) (x := x) h_div'
    rw [map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h_sum
    rw [map_zsmul]
  have hp_of_ne (p : (ZMod (ℓ ^ b))ˣ × ℤˣ)
      (hp : θ p • layerClassInvAct (splitInertia_star ℓ E) p φ y ≠ 0) :
      ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b g ε = p⁻¹ := by
    by_contra h_not
    have hθp : θ p = 0 := hθ0 p fun ⟨g, ε, hg⟩ ↦ h_not ⟨g⁻¹, ε, by cases ε <;> simp [layerClass, ← hg]⟩
    exact hp (by simp [hθp])
  rw [← h_artin_sum]
  refine Finset.sum_bij_ne_zero (fun p _ hp ↦ (⟨p, hp_of_ne p hp⟩ : J)) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ h ↦ congrArg Subtype.val h) (fun j _ hj ↦ ?_) (fun p _ hp ↦ ?_)
  · refine ⟨j.1, Finset.mem_univ _, fun h0 ↦ hj ?_, Subtype.eta j j.2⟩
    rw [hσ_eq j, ← layerClassInvAct_eq (splitInertia_star ℓ E) (hJ j) φ y]
    exact h0
  · congr 1
    exact (layerClassInvAct_eq (splitInertia_star ℓ E) (hJ ⟨p, hp_of_ne p hp⟩) φ y).trans
      (hσ_eq ⟨p, hp_of_ne p hp⟩).symm

/-- **Base change from `ℤ_[ℓ]` to any finite free `[New.PadicIntegerRing O ℓ]` and evaluation on
`layerTwistedHoms ℓ E O e ν b` (`dyadic-mainroute-check.md` §10 eq. (14) at `ℓ = 2`):**
`LocalizedAnnihilationStatement ℓ E b` (stated strictly over `ℤ_[ℓ]`) implies Stickelberger
annihilation `(∑ p, θ p * p.2^(e+1) * p.1.val^e) • φ = 0` for every `φ ∈ layerTwistedHoms ℓ E O e ν b`
over ANY `[New.PadicIntegerRing O ℓ]` whenever `ν ≤ b`. -/
theorem exists_theta_and_zsmul_eq_zero_of_localizedAnnihilation {ℓ e ν b : ℕ} [New.ThePrime ℓ]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    {O : Type} [CommRing O] [New.PadicIntegerRing O ℓ] (hνb : ν ≤ b)
    (hLA : LocalizedAnnihilationStatement ℓ E b)
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    {z₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz₀ : ∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z₀ p)) :
    ∃ θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ,
      (∀ p, (θ p : ℂ) = z₀ p - (𝔮.q : ℂ) * z₀ (p * q₀⁻¹)) ∧
      ∀ φ ∈ New.OddPart.layerTwistedHoms ℓ E O e ν b,
        (∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p * ((p.2 : ℤˣ) : ℤ) ^ (e + 1) *
          ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) ^ e) • φ = 0 := by
  classical
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨θ, hθ, h_kill_Z⟩ := hLA η hη 𝔮 q₀ hq₁ hq₂ hq_char z₀ hz₀
  have hθ0 := theta_eq_zero_of_not_exists_layerClass hη hq₁ hq₂ hz₀ hθ
  -- Base change `ℤ_[ℓ] → O` via a finite free `ℤ_[ℓ]`-basis of `O`.
  let f : ℤ_[ℓ] →+* O := algebraMap ℤ_[ℓ] O
  let qMap : New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ ν) →+* New.QuotSpan ((ℓ : O) ^ ν) :=
    Ideal.Quotient.lift (Ideal.span {(ℓ : ℤ_[ℓ]) ^ ν})
      ((Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ ν})).comp f) fun a ha ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      exact ⟨f c, by rw [map_mul, map_pow, map_natCast]⟩
  let bas := Module.Free.chooseBasis ℤ_[ℓ] O
  let : Fintype (Module.Free.ChooseBasisIndex ℤ_[ℓ] O) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[ℓ] O)
  let coordQ (k : Module.Free.ChooseBasisIndex ℤ_[ℓ] O) :
      New.QuotSpan ((ℓ : O) ^ ν) →ₗ[ℤ_[ℓ]] New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ ν) :=
    Submodule.mapQ ((Ideal.span {(ℓ : O) ^ ν}).restrictScalars ℤ_[ℓ])
      (Ideal.span {(ℓ : ℤ_[ℓ]) ^ ν}) (bas.coord k) fun a ha ↦ by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ha
      have h_smul : a = ((ℓ : ℤ_[ℓ]) ^ ν) • c := by
        rw [hc, Algebra.smul_def, map_pow, map_natCast]
      rw [Submodule.mem_comap, h_smul, map_smul, smul_eq_mul]
      exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  have h_decomp (y : New.QuotSpan ((ℓ : O) ^ ν)) :
      ∑ k, bas k • qMap (coordQ k y) = y := by
    induction y using Submodule.Quotient.induction_on with
    | _ a =>
      have h_term (k : Module.Free.ChooseBasisIndex ℤ_[ℓ] O) :
          bas k • qMap (coordQ k (Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ ν}) a)) =
            Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ ν}) (bas.repr a k • bas k) := by
        change bas k • Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ ν}) (f (bas.coord k a)) =
          Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ ν}) (bas.repr a k • bas k)
        change Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ ν}) (bas k * f (bas.coord k a)) = _
        congr 1
        rw [Algebra.smul_def, mul_comm]
        rfl
      change ∑ k, bas k • qMap (coordQ k (Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ ν}) a)) =
        Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ ν}) a
      rw [Finset.sum_congr rfl fun k _ ↦ h_term k, ← map_sum]
      exact congrArg (Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ ν})) (bas.sum_repr a)
  refine ⟨θ, hθ, fun φ hφ ↦ funext fun y ↦ ?_⟩
  obtain ⟨hφ_lc, hφ_add, hφ_conj, hφ_odd, hφ_unr, hφ_split⟩ := hφ
  have hφ_van : ∀ x : New.OddPart.layerKer ℓ E b, (x : Gal(New.Ω / E)) ∈ splitInertia ℓ E →
      φ x = 0 := by
    intro x hx
    rcases hx with hx_unr | hx_dec
    · exact hφ_unr x hx_unr
    · simp only [Set.mem_iUnion] at hx_dec
      obtain ⟨A, hAℓ, hxA⟩ := hx_dec
      exact hφ_split A hAℓ x hxA
  let φM : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := ν)
      (splitInertia_star ℓ E) :=
    ⟨⟨φ, hφ_lc, hφ_add, hφ_van⟩, LinearMap.mem_ker.2 (Subtype.ext (funext fun x ↦ by
      change φ ⟨New.conjGal x.1, _⟩ + φ x = 0
      rw [hφ_odd x ⟨New.conjGal x.1, _⟩ rfl, neg_add_cancel]))⟩
  let φk (k : Module.Free.ChooseBasisIndex ℤ_[ℓ] O) :
      New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := ν)
        (splitInertia_star ℓ E) :=
    ⟨⟨fun x u ↦ coordQ k (φ x u), hφ_lc.comp fun m u ↦ coordQ k (m u),
      fun x₁ x₂ ↦ funext fun u ↦ by simp [hφ_add x₁ x₂, map_add],
      fun x hx ↦ funext fun u ↦ by simp [hφ_van x hx]⟩,
      LinearMap.mem_ker.2 (Subtype.ext (funext fun x ↦ funext fun u ↦ by
        change coordQ k (φ ⟨New.conjGal x.1, _⟩ u) + coordQ k (φ x u) = 0
        rw [← map_add, hφ_odd x ⟨New.conjGal x.1, _⟩ rfl, Pi.neg_apply, neg_add_cancel, map_zero]))⟩
  have h_sum_O : ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
      θ p • layerClassInvAct (splitInertia_star ℓ E) p φM y = 0 := by
    funext u
    rw [Finset.sum_apply, Pi.zero_apply]
    have h_each_p (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) :
        (θ p • layerClassInvAct (splitInertia_star ℓ E) p φM y) u =
          ∑ k, bas k • qMap ((θ p • layerClassInvAct (splitInertia_star ℓ E) p (φk k) y) u) := by
      have h_coord (k : Module.Free.ChooseBasisIndex ℤ_[ℓ] O) :
          (layerClassInvAct (splitInertia_star ℓ E) p (φk k) y) u =
            coordQ k ((layerClassInvAct (splitInertia_star ℓ E) p φM y) u) := by
        by_cases hp : ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b g ε = p⁻¹
        · obtain ⟨g, ε, hg⟩ := hp
          rw [layerClassInvAct_eq _ hg (φk k) y, layerClassInvAct_eq _ hg φM y]
        · simp only [layerClassInvAct, dite_eq_right hp, Pi.zero_apply, map_zero]
      rw [← h_decomp ((θ p • layerClassInvAct (splitInertia_star ℓ E) p φM y) u)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pi.smul_apply, Pi.smul_apply, h_coord k, ← map_zsmul (coordQ k)]
    simp_rw [h_each_p]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.smul_sum, ← map_sum qMap]
    have hk0 := congrFun (h_kill_Z ν (φk k) y) u
    rw [Finset.sum_apply, Pi.zero_apply] at hk0
    rw [hk0, map_zero, smul_zero]
  have h_term (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) :
      θ p • layerClassInvAct (splitInertia_star ℓ E) p φM y =
        (θ p * ((p.2 : ℤˣ) : ℤ) ^ (e + 1) *
          ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) ^ e) • φ y := by
    by_cases hp : ∃ (g : Gal(New.Ω / E)) (ε : Bool), layerClass ℓ E b g ε = p⁻¹
    · obtain ⟨g, ε, hg⟩ := hp
      rw [layerClassInvAct_eq _ hg φM y]
      have h_gx : φ ⟨g * y.1 * g⁻¹, twistConj_mem_layerKer y.2 g false⟩ =
          New.Selmer.cyclotomicInv ℓ E O g ^ e • φ y :=
        hφ_conj g y ⟨g * y.1 * g⁻¹, twistConj_mem_layerKer y.2 g false⟩ rfl
      have h_tc : φ ⟨twistConj g ε y.1, twistConj_mem_layerKer y.2 g ε⟩ =
          (bif ε then (-1 : ℤ) else 1) • (New.Selmer.cyclotomicInv ℓ E O g ^ e • φ y) := by
        cases ε
        · simpa [twistConj] using h_gx
        · have h_odd := hφ_odd
            ⟨g * y.1 * g⁻¹, twistConj_mem_layerKer y.2 g false⟩
            ⟨twistConj g true y.1, twistConj_mem_layerKer y.2 g true⟩ (by simp [twistConj])
          rw [h_odd, h_gx]; simp
      obtain ⟨h1, h2⟩ := toZModPow_cyclotomicChar_inv_of_layerClass hg
      change θ p • φ ⟨twistConj g ε y.1, twistConj_mem_layerKer y.2 g ε⟩ = _
      rw [h_tc, cyclotomicInv_pow_smul_eq_zsmul hνb h1, h2, smul_smul, smul_smul]
      congr 1; rw [mul_pow, pow_succ]; ring
    · have hθp : θ p = 0 := hθ0 p fun ⟨g, ε, hg⟩ ↦ hp ⟨g⁻¹, ε, by cases ε <;> simp [layerClass, ← hg]⟩
      simp [hθp]
  rw [Pi.smul_apply, Pi.zero_apply, Finset.sum_smul, ← h_sum_O]
  exact Finset.sum_congr rfl fun p _ ↦ (h_term p).symm

/-- **Repaired localized annihilation on `layerTwistedHoms ℓ` (`GoldbachResearch` PR `#1501`,
`dyadic-mainroute-check.md` §10 eqs. (11)–(14) at `ℓ = 2`):** derives `∃ b ≥ b₀, ∀ χ ∈
layerTwistedHoms ℓ, Y • χ = 0` directly from `LocalizedAnnihilationStatement ℓ` +
`DeligneRibetStatement ℓ` (bypassing `BrumerStarkStatement` / defective printed Prop. 4.7 /
Prop. L completely). -/
theorem exists_nsmul_eq_zero_of_localizedAnnihilation_deligneRibet {ℓ e : ℕ} [New.ThePrime ℓ]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (hLA : ∀ b : ℕ, LocalizedAnnihilationStatement ℓ E b)
    (hDR : ∀ b n : ℕ, DeligneRibetStatement ℓ E b e n)
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    (hz₀ : ∀ (b : ℕ) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ), ∃ z : ℂ,
      IsDirichletValue (classCoeff ℓ η b p) 0 z)
    (hzₑ : ∀ (b : ℕ) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ), ∃ z : ℂ,
      IsDirichletValue (classCoeff ℓ η b p) (-(e : ℂ)) z)
    {Λ : ℚ} (hΛ : IsDirichletValue (fun I ↦ ((η I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ)) (Λ : ℂ))
    (hΛ0 : Λ ≠ 0) (g₁ : Gal(New.Ω / E)) {μ : ℕ}
    (hμ : ¬(ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ 1 - ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (e + 1))
    {Y : ℕ} (hY : (μ : ℤ) + padicValRat ℓ Λ ≤ padicValRat ℓ (Y : ℚ))
    (O : Type) [CommRing O] [New.PadicIntegerRing O ℓ] (ν b₀ : ℕ) :
    ∃ b, b₀ ≤ b ∧ ∀ χ ∈ New.OddPart.layerTwistedHoms ℓ E O e ν b, Y • χ = 0 := by
  set b : ℕ := max b₀ ν
  have hb₀ : b₀ ≤ b := le_max_left _ _
  have hνb : ν ≤ b := le_max_right _ _
  refine ⟨b, hb₀, ?_⟩
  choose z₀ hz₀ using hz₀ b
  choose zₑ hzₑ using hzₑ b
  have : NeZero (Module.finrank ℚ (maximalRealSubfield E) + 1).factorial :=
    ⟨Nat.factorial_ne_zero _⟩
  obtain ⟨𝔮, hη𝔮, h𝔮N, h𝔮_cong⟩ := exists_prime_cyclotomicChar_congr hη g₁ (μ + 1)
    (Module.finrank ℚ (maximalRealSubfield E) + 1).factorial
  have hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r := by
    intro r hr h_mem
    by_contra h_le
    obtain ⟨k, hk⟩ : r ∣ (Module.finrank ℚ (maximalRealSubfield E) + 1).factorial :=
      Nat.dvd_factorial hr.pos (not_lt.1 h_le)
    refine h𝔮N ?_
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h_mem
  obtain ⟨g₀, ε₀, hg₁, hg₂⟩ :=
    exists_layerClass_eq_of_prime hη b 𝔮 (by rw [hη𝔮]; exact one_ne_zero)
  have hq_ne : (1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1) ≠ 0 := by
    have h1 : (1 : ℤ) < (𝔮.q : ℤ) := mod_cast 𝔮.one_lt_q
    have h_lt : (1 : ℤ) < (𝔮.q : ℤ) ^ (e + 1) := one_lt_pow₀ h1 (Nat.succ_ne_zero e)
    omega
  have h_val : padicValInt ℓ ((1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1)) ≤ μ := by
    by_contra h_gt
    have h_dvd : ((ℓ : ℤ) ^ (μ + 1)) ∣ (1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1) :=
      (padicValInt_dvd_iff (μ + 1) _).2 (Or.inr (not_le.1 h_gt))
    have h_dvd' : (ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ (1 : ℤ_[ℓ]) - (𝔮.q : ℤ_[ℓ]) ^ (e + 1) := by
      have h3 := (PadicInt.pow_p_dvd_int_iff (p := ℓ) (μ + 1) _).2 h_dvd
      push_cast at h3; exact h3
    have h_pow : (ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ (𝔮.q : ℤ_[ℓ]) ^ (e + 1) -
        ((New.cyclotomicChar New.Ω ℓ g₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) ^ (e + 1) :=
      h𝔮_cong.trans (sub_dvd_pow_sub_pow _ _ _)
    refine hμ ?_
    have h_sum := dvd_add h_dvd' h_pow
    rwa [sub_add_sub_cancel] at h_sum
  set s : ℚ := (1 - (𝔮.q : ℚ) ^ (e + 1)) * Λ with hs_def
  have hq_ne' : (1 : ℚ) - (𝔮.q : ℚ) ^ (e + 1) ≠ 0 := by
    have h4 : (((1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq_ne
    push_cast at h4; exact h4
  have hs0 : s ≠ 0 := mul_ne_zero hq_ne' hΛ0
  have hs : (s : ℂ) =
      (1 - ((η 𝔮.asIdeal : ℤ) : ℂ) ^ (e + 1) * (𝔮.q : ℂ) ^ (e + 1)) * (Λ : ℂ) := by
    rw [hs_def, hη𝔮]; push_cast; ring
  have hs_val : padicValRat ℓ s ≤ padicValRat ℓ (Y : ℚ) := by
    have h5 : padicValRat ℓ s = padicValRat ℓ ((1 : ℚ) - (𝔮.q : ℚ) ^ (e + 1)) + padicValRat ℓ Λ :=
      padicValRat.mul hq_ne' hΛ0
    have h6 : padicValRat ℓ ((1 : ℚ) - (𝔮.q : ℚ) ^ (e + 1)) =
        padicValInt ℓ ((1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1)) := by
      rw [← padicValRat.of_int]; push_cast; rfl
    have h7 : (padicValInt ℓ ((1 : ℤ) - (𝔮.q : ℤ) ^ (e + 1)) : ℤ) ≤ μ := mod_cast h_val
    rw [h5, h6]; linarith
  obtain ⟨θ, hθ, h_kill⟩ := exists_theta_and_zsmul_eq_zero_of_localizedAnnihilation
    (O := O) (e := e) hνb (hLA b) hη hg₁ hg₂ hq_char hz₀
  obtain ⟨a, c, hc, h_eq⟩ := hDR b ν hνb η hη 𝔮 (layerClass ℓ E b g₀ ε₀) hg₁ hg₂ z₀ zₑ hz₀ hzₑ
    (fun p ↦ ((p.2 : ℤˣ) : ℤ) ^ (e + 1))
  set C : ℤ := ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p * ((p.2 : ℤˣ) : ℤ) ^ (e + 1) *
    ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) ^ e with hC
  have h_first : ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, ((((p.2 : ℤˣ) : ℤ) ^ (e + 1) : ℤ) : ℂ) *
      ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℂ) ^ e *
        (z₀ p - (𝔮.q : ℂ) * z₀ (p * (layerClass ℓ E b g₀ ε₀)⁻¹)) = (C : ℂ) := by
    rw [hC]; push_cast
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← hθ p]; ring
  have h_second : ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, ((((p.2 : ℤˣ) : ℤ) ^ (e + 1) : ℤ) : ℂ) *
      (zₑ p - (𝔮.q : ℂ) ^ (e + 1) * zₑ (p * (layerClass ℓ E b g₀ ε₀)⁻¹)) = (s : ℂ) := by
    rw [hs, ← sum_smoothed_eq hη hg₂ hzₑ hΛ]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Int.cast_pow]
  rw [h_first, h_second] at h_eq
  have h_rat : (c : ℚ) * ((C : ℚ) - s) = (ℓ : ℚ) ^ ν * a := by
    have h_cast : (((c : ℚ) * ((C : ℚ) - s) : ℚ) : ℂ) = (((ℓ : ℚ) ^ ν * a : ℚ) : ℂ) := by
      push_cast; exact h_eq
    exact_mod_cast h_cast
  have hc0 : (c : ℚ) ≠ 0 := fun h ↦ hc ((by exact_mod_cast h : c = 0) ▸ dvd_zero ℓ)
  set m : ℤ := c * C - (ℓ : ℤ) ^ ν * a with hm_def
  have hm : (m : ℚ) = c * s := by rw [hm_def]; push_cast; linarith
  have hm0 : m ≠ 0 := fun h ↦ mul_ne_zero hc0 hs0 (by rw [← hm, h, Int.cast_zero])
  have h_val_m : padicValInt ℓ m ≤ padicValInt ℓ (Y : ℤ) := by
    have h1 : padicValRat ℓ (m : ℚ) = padicValRat ℓ (c : ℚ) + padicValRat ℓ s := by
      rw [hm, padicValRat.mul hc0 hs0]
    have h2 : padicValRat ℓ (c : ℚ) = 0 := by
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hc, Nat.cast_zero]
    have h3 : padicValRat ℓ (m : ℚ) = padicValInt ℓ m := padicValRat.of_int
    have h5 : padicValRat ℓ ((Y : ℤ) : ℚ) = padicValInt ℓ (Y : ℤ) := padicValRat.of_int
    have h6 : ((padicValInt ℓ m : ℕ) : ℤ) ≤ ((padicValInt ℓ (Y : ℤ) : ℕ) : ℤ) := by
      rw [← h3, ← h5, h1, h2, zero_add, Int.cast_natCast]; exact hs_val
    exact Nat.cast_le.1 h6
  have hB : ∀ χ : New.OddPart.layerKer ℓ E b → Unit → New.QuotSpan ((ℓ : O) ^ ν),
      ((ℓ : ℤ) ^ ν) • χ = 0 := fun χ ↦ by
    have h_nat : ℓ ^ ν • χ = 0 := funext fun g ↦ funext fun u ↦ New.Selmer.nsmul_quot_eq_zero dvd_rfl _
    rw [← natCast_zsmul, Nat.cast_pow] at h_nat
    exact h_nat
  intro χ hχ
  have hm_kill : m • χ = 0 := by
    rw [hm_def, sub_smul, mul_smul, h_kill χ hχ, smul_zero, mul_smul, hB, sub_zero]
  have h_final : (Y : ℤ) • χ = 0 :=
    zsmul_eq_zero_of_padicValInt_le (p := ℓ) (n := ν) hB hm0 h_val_m hm_kill
  rwa [natCast_zsmul] at h_final

end DyadicBSAndAssembly

/-! ## M2 Wave 3A: Unconditional analytic continuation of `classCoeff` and `relChar` (zero `Lib.Tate`) -/

section AnalyticContinuation

open NumberField Finset
open scoped Pointwise

/-- For any number field `K`, any nonzero ideal `m`, any narrow ray-class character `η` modulo `m`
with `‖η I‖ ≤ 1`, and any `k : ℂ` with `k ≠ 1`, the Dirichlet series of `η` has an analytic
continuation value at `k` (`New.IsDirichletValue`). -/
theorem isDirichletValue_of_rayChar {K : Type} [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) {η : Ideal (𝓞 K) → ℂ}
    (hη_top : η ⊤ = 1) (hη_mul : ∀ I J : Ideal (𝓞 K), η (I * J) = η I * η J)
    (hη_zero : ∀ I : Ideal (𝓞 K), η I = 0 ↔ I = ⊥ ∨ I ⊔ m ≠ ⊤)
    (hη_span : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ m → (∀ φ : K →+* ℝ, 0 < φ (α : K)) →
      η (Ideal.span {α}) = 1)
    (hη_le : ∀ I : Ideal (𝓞 K), ‖η I‖ ≤ 1) (k : ℂ) :
    ∃ z : ℂ, New.IsDirichletValue η k z := by
  classical
  obtain ⟨L, ⟨hL_diff, hL_dir⟩, -⟩ :=
    New.exists_entire_rayHeckeL_ne_zero_of_re_gt K hm
      { toFun := η
        map_mul' := hη_mul
        map_top' := hη_top
        eq_zero_iff' := hη_zero
        map_span' := hη_span }
  let isPrin : Prop := ∀ I : Ideal (𝓞 K), I ≠ ⊥ → I ⊔ m = ⊤ → η I = 1
  let f : ℂ → ℂ := fun s ↦ if isPrin then L s / (s - 1) else L s
  refine ⟨f k, f, ?_, fun s hs ↦ ?_, rfl⟩
  · by_cases hp : isPrin
    · simp only [f, hp, ↓reduceIte]
      exact hL_diff.differentiableOn.div (differentiableOn_id.sub (differentiableOn_const 1))
        fun s hs ↦ sub_ne_zero.2 (by simpa using hs)
    · simp only [f, hp, ↓reduceIte]
      exact hL_diff.differentiableOn
  · have h_summ : Summable fun I : Ideal (𝓞 K) ↦ η I * (Ideal.absNorm I : ℂ) ^ (-s) := by
      refine (New.summable_absNorm_rpow (K := K) hs).of_norm_bounded fun I ↦ ?_
      rw [norm_mul]
      by_cases hI : I = ⊥
      · subst hI
        have h0 : η ⊥ = 0 := (hη_zero ⊥).2 (Or.inl rfl)
        simp [h0, Real.rpow_nonneg]
      · have hI_pos : (0 : ℝ) < Ideal.absNorm I :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI))
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hI_pos, Complex.neg_re]
        calc ‖η I‖ * (Ideal.absNorm I : ℝ) ^ (-s.re)
            ≤ 1 * (Ideal.absNorm I : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (hη_le I) (Real.rpow_nonneg hI_pos.le _)
          _ = (Ideal.absNorm I : ℝ) ^ (-s.re) := one_mul _
    have h_eq : ∑' I : Ideal (𝓞 K), η I * (I.absNorm : ℂ) ^ (-s) = f s := by
      have h_dir : L s = (if isPrin then s - 1 else 1) *
          ∑' I : Ideal (𝓞 K), η I * (I.absNorm : ℂ) ^ (-s) := hL_dir s hs
      have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by rw [h] at hs; norm_num at hs
      by_cases hp : isPrin
      · simp only [f, hp, ↓reduceIte]
        rw [ite_eq_left hp] at h_dir
        rw [h_dir, mul_div_cancel_left₀ _ hs1]
      · simp only [f, hp, ↓reduceIte]
        rw [ite_eq_right hp, one_mul] at h_dir
        exact h_dir.symm
    rw [← h_eq]
    exact h_summ.hasSum

private lemma norm_int_pos_of_totallyReal_pos {K : Type} [Field K] [NumberField K]
    [IsTotallyReal K] {α : 𝓞 K} (hpos : ∀ φ : K →+* ℝ, 0 < φ (α : K)) :
    0 < Algebra.norm ℤ α := by
  have h_pos_C : (0 : ℝ) < (Algebra.norm ℚ (α : K) : ℝ) := by
    have h_prod : ((Algebra.norm ℚ (α : K) : ℚ) : ℂ) = ∏ ψ : K →ₐ[ℚ] ℂ, ψ (α : K) := by
      change algebraMap ℚ ℂ (Algebra.norm ℚ (α : K)) = ∏ ψ : K →ₐ[ℚ] ℂ, ψ (α : K)
      exact Algebra.norm_eq_prod_embeddings ℚ ℂ (α : K)
    have h_each (ψ : K →ₐ[ℚ] ℂ) : ∃ r : ℝ, 0 < r ∧ ψ (α : K) = (r : ℂ) := by
      have hreal := IsTotallyReal.isReal (InfinitePlace.mk ψ.toRingHom)
      rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff, RingHom.ext_iff] at hreal
      have h_im0 (y : K) : (ψ y).im = 0 := by
        have h_conj : starRingEnd ℂ (ψ y) = ψ y := by
          have hy := hreal y
          rcases InfinitePlace.embedding_mk_eq ψ.toRingHom with h | h
          · rw [h] at hy; exact hy
          · rw [h] at hy; simpa using congrArg (starRingEnd ℂ) hy
        exact Complex.conj_eq_iff_im.1 h_conj
      let rEmb : K →+* ℝ :=
        { toFun y := (ψ y).re
          map_one' := by simp
          map_mul' a b := by simp [Complex.mul_re, h_im0 a]
          map_zero' := by simp
          map_add' a b := by simp }
      exact ⟨rEmb (α : K), hpos rEmb, Complex.ext rfl (by simpa using h_im0 (α : K))⟩
    choose r hr_pos hr_eq using h_each
    have h_prod_r : ((Algebra.norm ℚ (α : K) : ℝ) : ℂ) = ((∏ ψ : K →ₐ[ℚ] ℂ, r ψ : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod, Complex.ofReal_ratCast, h_prod]
      simp [hr_eq]
    have h_eq_r : (Algebra.norm ℚ (α : K) : ℝ) = ∏ ψ : K →ₐ[ℚ] ℂ, r ψ :=
      Complex.ofReal_injective h_prod_r
    rw [h_eq_r]
    exact Finset.prod_pos fun ψ _ ↦ hr_pos ψ
  have h_coe : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : K) := Algebra.coe_norm_int α
  have h_q_pos : (0 : ℚ) < Algebra.norm ℚ (α : K) := by exact_mod_cast h_pos_C
  exact_mod_cast (h_coe.symm ▸ h_q_pos : (0 : ℚ) < (Algebra.norm ℤ α : ℚ))

private lemma norm_int_cast_zmod_eq_one_of_sub_mem {K : Type} [Field K] [NumberField K]
    {q : ℕ} [NeZero q] {α : 𝓞 K} (hcong : α - 1 ∈ Ideal.span {(q : 𝓞 K)}) :
    ((Algebra.norm ℤ α : ℤ) : ZMod q) = 1 := by
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.1 hcong
  have hα_eq : α = 1 + (q : 𝓞 K) * β := by linear_combination hβ
  let L_int : 𝓞 K →ₗ[ℤ] 𝓞 K := LinearMap.mul ℤ (𝓞 K) α
  let L_q : 𝓞 K →ₗ[ℤ] 𝓞 K := LinearMap.mul ℤ (𝓞 K) β
  have h_eq_lm : L_int = LinearMap.id + (q : ℤ) • L_q :=
    LinearMap.ext fun y ↦ by
      change α * y = y + (q : ℤ) • (β * y)
      rw [hα_eq, add_mul, one_mul, zsmul_eq_mul, Int.cast_natCast, mul_assoc]
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  have h_det : LinearMap.det L_int = (LinearMap.toMatrix b b L_int).det :=
    (LinearMap.det_toMatrix b L_int).symm
  have h_mat : (Int.castRingHom (ZMod q)).mapMatrix (LinearMap.toMatrix b b L_int) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, h_eq_lm, map_add, map_zsmul,
      LinearMap.toMatrix_id, Matrix.add_apply, Matrix.smul_apply, eq_intCast, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, Int.cast_natCast, ZMod.natCast_self]
  have h_det_mod : ((LinearMap.det L_int : ℤ) : ZMod q) = 1 := by
    change (Int.castRingHom (ZMod q)) (LinearMap.det L_int) = 1
    rw [h_det, RingHom.map_det, h_mat, Matrix.det_one]
  simpa [Algebra.norm_apply, L_int] using h_det_mod

private lemma sup_span_natCast_eq_top_iff_notMem {K : Type} [Field K] [NumberField K]
    {q : ℕ} {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    I ⊔ Ideal.span {(q : 𝓞 K)} = ⊤ ↔ ∀ v : New.FinPlace K, (q : 𝓞 K) ∈ v.asIdeal → ¬v.asIdeal ∣ I := by
  constructor
  · intro hsup v hv hdvd
    have hI_le : I ≤ v.asIdeal := Ideal.dvd_iff_le.1 hdvd
    have hq_le : Ideal.span {(q : 𝓞 K)} ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hv
    exact v.isPrime.ne_top (top_unique (hsup ▸ sup_le hI_le hq_le))
  · intro hnot
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (I ⊔ Ideal.span {(q : 𝓞 K)}) hne
    have hI_le : I ≤ M := le_sup_left.trans hle
    have hq_le : Ideal.span {(q : 𝓞 K)} ≤ M := le_sup_right.trans hle
    have hM_ne : M ≠ ⊥ := fun hbot ↦ hI (le_bot_iff.1 (hbot ▸ hI_le))
    exact hnot ⟨M, hM.isPrime, hM_ne⟩ ((Ideal.span_singleton_le_iff_mem M).1 hq_le)
      (Ideal.dvd_iff_le.2 hI_le)

private lemma exists_pow_le_ker_artinAt {K : Type} [Field K] [NumberField K] [Algebra K New.Ω]
    (χ : New.QZChar Gal(New.Ω / K)) (v : New.FinPlace K) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ (α : 𝓞 K) (hα : (α : K) ≠ 0), α - 1 ∈ v.asIdeal ^ k →
      New.QZChar.abelianLift χ
        (New.artinAt Gal(New.Ω / K) v (New.ideleAt v (New.principalIdele (Units.mk0 (α : K) hα)))) = 1 := by
  have h_open : IsOpen (((New.QZChar.abelianLift χ).comp (New.artinAt Gal(New.Ω / K) v)).ker :
      Set (New.LocField v)ˣ) :=
    New.QZChar.continuous_iff_forall_isOpen_ker_comp.1 (New.continuous_hom_locField_units _) χ
  have h_nhds : (((New.QZChar.abelianLift χ).comp (New.artinAt Gal(New.Ω / K) v)).ker :
      Set (New.LocField v)ˣ) ∈ nhds (1 : (New.LocField v)ˣ) := h_open.mem_nhds (one_mem _)
  have h_ind : Topology.IsInducing (Units.embedProduct (New.LocField v)) := ⟨rfl⟩
  rw [h_ind.nhds_eq_comap, Filter.mem_comap, nhds_prod_eq] at h_nhds
  obtain ⟨t, ht, hU_sub⟩ := h_nhds
  rw [Filter.mem_prod_iff] at ht
  obtain ⟨U₁, hU₁, U₂, hU₂, ht_sub⟩ := ht
  have hU_inv : (fun x : New.LocField v ↦ MulOpposite.op x⁻¹) ⁻¹' U₂ ∈ nhds (1 : New.LocField v) :=
    (MulOpposite.continuous_op.continuousAt.comp
      (continuousAt_inv₀ (one_ne_zero : (1 : New.LocField v) ≠ 0))).preimage_mem_nhds
      (by simpa using hU₂)
  let U : Set (New.LocField v) := U₁ ∩ (fun x : New.LocField v ↦ MulOpposite.op x⁻¹) ⁻¹' U₂
  have hU : U ∈ nhds (1 : New.LocField v) := Filter.inter_mem hU₁ hU_inv
  have hU0 : (fun x : New.LocField v ↦ x + 1) ⁻¹' U ∈ nhds (0 : New.LocField v) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hU0
  set g₀ : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hg₀ : g₀ ≠ 0 := by simp [g₀]
  set n : ℤ := g₀.log
  have hn : WithZero.exp n = g₀ := WithZero.exp_log hg₀
  set k : ℕ := max 1 (1 - n).toNat with hk_def
  refine ⟨k, le_max_left _ _, fun α hα hmem ↦ ?_⟩
  have h_val_sub : Valued.v.restrict (algebraMap K (New.LocField v) ((α - 1 : 𝓞 K) : K)) < γ.val := by
    refine Valued.v.restrict_lt_iff_lt_embedding.2 ?_
    rw [New.v_algebraMap_eq_intValuation]
    have h_le : v.intValuation (α - 1) ≤ WithZero.exp (-(k : ℤ)) :=
      (v.intValuation_le_pow_iff_dvd (α - 1) k).2 (Ideal.dvd_span_singleton.2 hmem)
    refine h_le.trans_lt ?_
    change WithZero.exp (-(k : ℤ)) < g₀
    rw [← hn, WithZero.exp_lt_exp]
    have h1 : 1 - n ≤ (k : ℤ) := by
      have : (1 - n).toNat ≤ k := le_max_right _ _
      omega
    omega
  have h_in_U : algebraMap K (New.LocField v) (α : K) ∈ U := by
    have h_eq : algebraMap K (New.LocField v) ((α - 1 : 𝓞 K) : K) + 1 =
        algebraMap K (New.LocField v) (α : K) := by
      push_cast; ring
    have h_pre := hγ h_val_sub
    simpa [h_eq] using h_pre
  have h_val_id : ((New.ideleAt v (New.principalIdele (Units.mk0 (α : K) hα)) :
      (New.LocField v)ˣ) : New.LocField v) = algebraMap K (New.LocField v) (α : K) := rfl
  have h_mem_ker : New.ideleAt v (New.principalIdele (Units.mk0 (α : K) hα)) ∈
      ((New.QZChar.abelianLift χ).comp (New.artinAt Gal(New.Ω / K) v)).ker :=
    hU_sub (ht_sub ⟨by simpa [h_val_id] using h_in_U.1, by simpa [h_val_id] using h_in_U.2⟩)
  exact h_mem_ker

/-- **Existence of a narrow ray-class modulus for the quadratic symbol `ε` of `E / E⁺` (pure
`Lib.ClassField`, zero `Lib.Tate`):** there is a nonzero ideal `m_ε` of `𝓞 E⁺` supported on
exactly the ramified primes `{v | ε v = 0}` such that `ε (Ideal.span {α}) = 1` for every totally
positive `α ∈ 𝓞 E⁺` with `α ≡ 1 (mod m_ε)`. -/
theorem exists_relSymbol_modulus {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E New.Ω] {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hε : IsRelSymbol 1 E ε) :
    ∃ m : Ideal (𝓞 (maximalRealSubfield E)), m ≠ ⊥ ∧
      (∀ I : Ideal (𝓞 (maximalRealSubfield E)), I ≠ ⊥ → (ε I = 0 ↔ I ⊔ m ≠ ⊤)) ∧
      ∀ α : 𝓞 (maximalRealSubfield E), α ≠ 0 → α - 1 ∈ m →
        (∀ φ : maximalRealSubfield E →+* ℝ, 0 < φ (α : maximalRealSubfield E)) →
        ε (Ideal.span {α}) = 1 := by
  classical
  let F := maximalRealSubfield E
  have h_cyc : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (p := 2)
      (by rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two])
  obtain ⟨χ, hχ⟩ : ∃ χ : New.QZChar Gal(New.Ω / F), New.IsProGalois (New.QZChar.ker χ) E New.Ω :=
    New.exists_isProGalois_ker_of_isCyclic (K := F) (L := E) h_cyc
  obtain ⟨h_ker, h_index⟩ :=
    New.eq_fixingSubgroup_of_isProGalois (K := F) (L := E) (V := New.QZChar.ker χ)
  have hχ_fix (τ : Gal(New.Ω / F)) :
      χ.val τ = 0 ↔ ∀ x : E, τ (algebraMap E New.Ω x) = algebraMap E New.Ω x := by
    rw [← New.QZChar.mem_ker_iff, h_ker]
    exact ⟨fun h x ↦ h ⟨algebraMap E New.Ω x, x, rfl⟩,
      fun h ⟨_, x, rfl⟩ ↦ h x⟩
  have hχ_two (τ : Gal(New.Ω / F)) : 2 • χ.val τ = 0 := by
    have h_mem : τ ^ 2 ∈ New.QZChar.ker χ := by
      have h := Subgroup.pow_index_mem (New.QZChar.ker χ) τ
      rwa [h_index, Algebra.IsQuadraticExtension.finrank_eq_two] at h
    have h_zero : χ.val (τ ^ 2) = 0 := (New.QZChar.mem_ker_iff χ).1 h_mem
    rwa [pow_two, New.QZChar.apply_mul, ← two_nsmul] at h_zero
  have hχ_conj (c : Gal(New.Ω / F)) (hc : New.IsComplexConj c) : χ.val c ≠ 0 :=
    fun h_zero ↦ hc.false_of_isTotallyComplex (c := (⟨c, h_zero⟩ : New.QZChar.ker χ))
  -- The finite set `S_ram` of ramified primes `{v | ε v = 0}`.
  have h_ram_fin : {v : New.FinPlace F | ε v.asIdeal = 0}.Finite := by
    refine (finite_ramified_over_real (E := E)).image (fun w : New.FinPlace E ↦ w.below F) |>.subset
      fun v hv ↦ ?_
    obtain ⟨w, hw, hs, hq⟩ := hε.exists_ramified_of_apply_eq_zero v hv
    exact ⟨w, ⟨hs, by rw [hw]; exact hq⟩, hw⟩
  let S_ram : Finset (New.FinPlace F) := h_ram_fin.toFinset
  have hS_ram (v : New.FinPlace F) : v ∈ S_ram ↔ ε v.asIdeal = 0 := h_ram_fin.mem_toFinset
  choose k_ram hk_pos hk_ker using fun v : New.FinPlace F ↦ exists_pow_le_ker_artinAt χ v
  let m : Ideal (𝓞 F) := ∏ v ∈ S_ram, v.asIdeal ^ k_ram v
  have hm_ne : m ≠ ⊥ := by
    refine Finset.prod_ne_zero_iff.2 fun v _ ↦ pow_ne_zero _ v.ne_bot
  -- At every unramified prime `v ∉ S_ram`, `expUnit (abelianLift χ (artinAt v x)) = ε(v)^ord_v(x)`.
  have h_unram_eval (v : New.FinPlace F) (hv : v ∉ S_ram) {α : 𝓞 F} (hα : (α : F) ≠ 0) :
      ((New.QZ.expUnit (New.QZChar.abelianLift χ
        (New.artinAt Gal(New.Ω / F) v
          (New.ideleAt v (New.principalIdele (Units.mk0 (α : F) hα))))) : ℂˣ) : ℂ) =
      ((ε v.asIdeal : ℤ) : ℂ) ^ multiplicity v.asIdeal (Ideal.span {α}) := by
    have hv_ne0 : ε v.asIdeal ≠ 0 := fun h ↦ hv ((hS_ram v).2 h)
    obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap F E) v
    change w.below F = v at hw
    have hA : New.IsPlaceOver (New.placeOver w) w := w.isPlaceOver_placeOver
    have hAv : New.IsPlaceOver (New.placeOver w) v := hw ▸ hA.isPlaceOver_below
    have h_exp_ord : -(v.valuation F (α : F)).log = (multiplicity v.asIdeal (Ideal.span {α}) : ℤ) := by
      have h1 : v.valuation F (α : F) = v.intValuation α :=
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (R := 𝓞 F) v α
      have hα' : α ≠ 0 := fun h ↦ hα (by simp [h])
      rw [h1, v.intValuation_eq_exp_neg_multiplicity hα', WithZero.log_exp, neg_neg]
    by_cases h_split : star w ≠ w
    · have hε1 : ε v.asIdeal = 1 := by
        rw [← hw]; exact hε.apply_of_split w (natCast_one_notMem _) h_split
      have h_dec : New.decompGroup Gal(New.Ω / F) (New.placeOver w) ≤ New.QZChar.ker χ := fun τ hτ ↦ by
        rw [New.QZChar.mem_ker_iff, hχ_fix]
        by_contra h_nfix
        have h_res (y : E) : τ (algebraMap E New.Ω y) = algebraMap E New.Ω (star y) := by
          have h_m : τ.restrictNormal E ∈
              ({1, IsCMField.complexConj E} : Finset (E ≃ₐ[F] E)) :=
            New.pair_complexConj_eq_univ (E := E) ▸ Finset.mem_univ _
          rw [Finset.mem_insert, Finset.mem_singleton] at h_m
          rcases h_m with h1 | hc
          · exact absurd (fun y ↦ by rw [← τ.restrictNormal_commutes E y, h1, AlgEquiv.one_apply]) h_nfix
          · rw [← τ.restrictNormal_commutes E y, hc, New.complexConj_apply_eq_star]
        refine h_split (IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y ↦ ?_))
        rw [New.mem_star_place, ← hA (star y), ← hA y]
        have h1 := New.smul_apply_smul_lt_one_iff (A := New.placeOver w) τ
          (x := algebraMap E New.Ω (y : E))
        have h_stab : τ • New.placeOver w = New.placeOver w := hτ
        rw [h_stab] at h1
        have h2 : τ • algebraMap E New.Ω (y : E) = algebraMap E New.Ω ((star y : 𝓞 E) : E) := h_res y
        rwa [h2] at h1
      have h_dec_v : New.decompGroup Gal(New.Ω / F) (New.placeOver v) ≤ New.QZChar.ker χ := by
        obtain ⟨g, hg⟩ := hAv.exists_smul (Γ := Gal(New.Ω / F)) v.isPlaceOver_placeOver
        intro t ht
        rw [← hg] at ht
        have h1 : g⁻¹ * t * g⁻¹⁻¹ ∈ New.decompGroup Gal(New.Ω / F) (New.placeOver w) := by
          have h_conj := New.conj_mem_decompGroup_smul (g := g⁻¹) ht
          have h_inv : g⁻¹ • g • New.placeOver w = New.placeOver w := inv_smul_smul g (New.placeOver w)
          rwa [h_inv] at h_conj
        have h2 : New.QZChar.toHom χ (g⁻¹ * t * g⁻¹⁻¹) = 1 := h_dec h1
        rw [inv_inv, map_mul, map_mul, map_inv, mul_comm (New.QZChar.toHom χ g)⁻¹ _,
          inv_mul_cancel_right] at h2
        exact h2
      have h_triv := (v.isPlaceOver_placeOver.artinAt_trivial_iff_decompGroup_le χ).2 h_dec_v
        (New.ideleAt v (New.principalIdele (Units.mk0 (α : F) hα)))
      rw [h_triv, map_one, Units.val_one, hε1, Int.cast_one, one_pow]
    · rw [not_not] at h_split
      have hq_ne : w.q ≠ v.q := fun hq ↦ hv_ne0 (hw ▸ hε.apply_of_ramified w h_split (hw.symm ▸ hq))
      have hε_neg : ε v.asIdeal = -1 := by
        rw [← hw]; exact hε.apply_of_inert w (natCast_one_notMem _) h_split (hw.symm ▸ hq_ne)
      have h_frob (τ : Gal(New.Ω / F)) (hτ : New.IsFrob (New.placeOver w) v.q τ) : χ.val τ ≠ 0 := by
        intro h0
        have h_fix := (hχ_fix τ).1 h0
        refine hq_ne (le_antisymm ?_ ?_)
        · exact q_le_of_isFrob_gal hA v.one_lt_q h_fix hτ
        · obtain ⟨σ, hσ⟩ := hA.exists_isFrob Gal(New.Ω / E)
          exact q_le_of_isFrob_gal hAv w.one_lt_q
            (fun y ↦ by rw [IsScalarTower.algebraMap_apply F E New.Ω]; exact σ.commutes _) hσ
      have h_ine_w : New.inertiaGroup Gal(New.Ω / F) (New.placeOver w) ≤ New.QZChar.ker χ := by
        intro σ hσ
        rw [New.QZChar.mem_ker_iff]
        by_contra hσ0
        obtain ⟨τ, hτ⟩ := hAv.exists_isFrob Gal(New.Ω / F)
        have h_mul : New.IsFrob (New.placeOver w) (v.q * 1) (τ * σ) := hτ.mul_iff.2 hσ
        rw [mul_one] at h_mul
        refine h_frob (τ * σ) h_mul ?_
        rw [New.QZChar.apply_mul]
        have h_half (c : New.QZ) (hc2 : 2 • c = 0) (hc0 : c ≠ 0) : c = New.QZ.ofZMod 2 1 := by
          rcases Fin.exists_fin_two.1 (New.QZ.exists_ofZMod hc2) with h0 | h1
          · exact absurd (h0.symm.trans (map_zero _)) hc0
          · exact h1.symm
        rw [h_half _ (hχ_two τ) (h_frob τ hτ), h_half _ (hχ_two σ) hσ0, ← two_nsmul,
          ← h_half _ (hχ_two τ) (h_frob τ hτ), hχ_two τ]
      have h_ine_v : New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ New.QZChar.ker χ :=
        inertiaGroup_le_ker_of_isPlaceOver hAv v.isPlaceOver_placeOver h_ine_w
      obtain ⟨τ, hτ⟩ := hAv.exists_isFrob Gal(New.Ω / F)
      have h_art := hAv.abelianLift_artinAt_of_inertiaGroup_le_ker χ h_ine_w hτ (Units.mk0 (α : F) hα)
      have h_ord_eq : (v.valuation F (Units.mk0 (α : F) hα : F)).log =
          -(multiplicity v.asIdeal (Ideal.span {α}) : ℤ) := by
        rw [Units.val_mk0]
        omega
      rw [h_art, h_ord_eq]
      have h_exp_τ : ((New.QZ.expUnit (Multiplicative.ofAdd (χ.val τ)) : ℂˣ) : ℂ) = -1 := by
        have h_ne1 : New.QZ.expUnit (Multiplicative.ofAdd (χ.val τ)) ≠ 1 := by
          intro h1
          have h2 := New.QZ.expUnit_eq_one_iff.1 h1
          exact h_frob τ hτ (Multiplicative.ofAdd.injective h2)
        have h_sq : ((New.QZ.expUnit (Multiplicative.ofAdd (χ.val τ)) : ℂˣ) : ℂ) ^ 2 = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← map_pow]
          have h3 : (Multiplicative.ofAdd (χ.val τ)) ^ 2 = 1 := congrArg Multiplicative.ofAdd (hχ_two τ)
          rw [h3, map_one, Units.val_one]
        rcases mul_self_eq_one_iff.1 ((pow_two _).symm.trans h_sq) with h1 | hneg
        · exact absurd (Units.ext h1) h_ne1
        · exact hneg
      have h_zpow : Multiplicative.ofAdd ((-(multiplicity v.asIdeal (Ideal.span {α}) : ℤ)) • χ.val τ) =
          (Multiplicative.ofAdd (χ.val τ)) ^ (-(multiplicity v.asIdeal (Ideal.span {α}) : ℤ)) := by
        rw [ofAdd_zsmul]
      rw [h_zpow, map_zpow, Units.val_zpow_eq_zpow_val, h_exp_τ, zpow_neg, zpow_natCast, ← inv_pow,
        inv_neg, inv_one, hε_neg, Int.cast_neg, Int.cast_one]
  refine ⟨m, hm_ne, fun I hI ↦ ?_, fun α hα hmem hpos ↦ ?_⟩
  · constructor
    · intro hε0 hsup
      induction I using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => exact absurd rfl hI
      | h₂ J hJ =>
        obtain rfl : J = 1 := isUnit_iff_eq_one.1 hJ
        rw [map_one] at hε0; exact one_ne_zero hε0
      | h₃ J P hJ hP ih =>
        have hP_bot : P ≠ ⊥ := hP.ne_zero
        have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_bot).1 hP
        have hPJ_sup := Ideal.isCoprime_iff_sup_eq.2 hsup
        have hP_sup : P ⊔ m = ⊤ := Ideal.isCoprime_iff_sup_eq.1 (IsCoprime.mul_left_iff.1 hPJ_sup).1
        have hJ_sup : J ⊔ m = ⊤ := Ideal.isCoprime_iff_sup_eq.1 (IsCoprime.mul_left_iff.1 hPJ_sup).2
        rw [map_mul] at hε0
        rcases mul_eq_zero.1 hε0 with hP0 | hJ0
        · let v : New.FinPlace F := ⟨P, hP_prime, hP_bot⟩
          have hv : v ∈ S_ram := (hS_ram v).2 hP0
          have hm_le : m ≤ P := (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv)).trans
            (Ideal.pow_le_self (Nat.pos_iff_ne_zero.1 (hk_pos v)))
          exact hP_prime.ne_top (top_unique (hP_sup ▸ sup_le le_rfl hm_le))
        · exact ih hJ hJ0 hJ_sup
    · intro hne
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (I ⊔ m) hne
      have hI_le : I ≤ M := le_sup_left.trans hle
      have hm_le : m ≤ M := le_sup_right.trans hle
      obtain ⟨v, hv_mem, hv_le⟩ : ∃ v ∈ S_ram, v.asIdeal ^ k_ram v ≤ M := by
        have h_prod : (∏ v ∈ S_ram, v.asIdeal ^ k_ram v) ≤ M := hm_le
        by_contra h_none
        push Not at h_none
        have h_prod_not : ∀ S' : Finset (New.FinPlace F),
            (∀ v ∈ S', ¬v.asIdeal ^ k_ram v ≤ M) → ¬(∏ v ∈ S', v.asIdeal ^ k_ram v) ≤ M := by
          intro S'
          induction S' using Finset.induction_on with
          | empty =>
            intro _
            rw [Finset.prod_empty, Ideal.one_eq_top]
            exact fun h ↦ hM.ne_top (top_unique h)
          | insert a s ha ih =>
            intro h_all
            rw [Finset.prod_insert ha]
            intro hle'
            rcases hM.isPrime.mul_le.1 hle' with h1 | h2
            · exact h_all a (Finset.mem_insert_self a s) h1
            · exact ih (fun v hv ↦ h_all v (Finset.mem_insert_of_mem hv)) h2
        exact h_prod_not S_ram h_none h_prod
      have hv_le_M : v.asIdeal ≤ M := hM.isPrime.le_of_pow_le hv_le
      have h_eq : v.asIdeal = M := v.isMaximal.eq_of_le hM.ne_top hv_le_M
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 (h_eq ▸ hI_le)
      rw [hJ, map_mul, (hS_ram v).1 hv_mem, zero_mul]
  · -- `ε (Ideal.span {α}) = 1` for totally positive `α` with `α - 1 ∈ m`.
    have hα_F : (α : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hα
    let b : Fˣ := Units.mk0 (α : F) hα_F
    have h_norm_pos : 0 < Algebra.norm ℚ (b : F) := by
      have h1 := norm_int_pos_of_totallyReal_pos hpos
      have h_coe : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : F) := Algebra.coe_norm_int α
      exact_mod_cast (h_coe ▸ (show (0 : ℚ) < (Algebra.norm ℤ α : ℚ) by exact_mod_cast h1))
    have h_artin_one : New.QZChar.abelianLift χ (New.artinMap Gal(New.Ω / F) (New.principalIdele b)) = 1 :=
      (New.abelianLift_artinMap_principalIdele_eq_one_iff hχ_conj b).2 h_norm_pos
    rw [New.abelianLift_artinMap_eq_finprod] at h_artin_one
    have h_exp_one : ((New.QZ.expUnit (∏ᶠ v : New.FinPlace F,
        New.QZChar.abelianLift χ (New.artinAt Gal(New.Ω / F) v (New.ideleAt v (New.principalIdele b)))) :
          ℂˣ) : ℂ) = 1 := by
      rw [h_artin_one, map_one, Units.val_one]
    have h_ram_one (v : New.FinPlace F) (hv : v ∈ S_ram) :
        New.QZChar.abelianLift χ (New.artinAt Gal(New.Ω / F) v (New.ideleAt v (New.principalIdele b))) = 1 := by
      refine hk_ker v α hα_F ?_
      exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv) hmem
    -- Support of the finprod is finite (contained in primes dividing `Ideal.span {α}` off `S_ram`).
    have h_span_ne : Ideal.span {α} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hα
    let T_α : Finset (New.FinPlace F) :=
      ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).toFinset.attach).image fun P ↦
        ⟨P.1,
          Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P.1
            (Multiset.mem_toFinset.1 P.2)),
          (UniqueFactorizationMonoid.prime_of_normalized_factor P.1
            (Multiset.mem_toFinset.1 P.2)).ne_zero⟩
    have h_mult_zero (v : New.FinPlace F) (hv : v ∉ T_α) :
        multiplicity v.asIdeal (Ideal.span {α}) = 0 := by
      refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hv ?_
      have h_mem : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α}) :=
        (Ideal.mem_normalizedFactors_iff h_span_ne).2 ⟨v.isPrime, Ideal.dvd_iff_le.1 hdvd⟩
      exact Finset.mem_image.2 ⟨⟨v.asIdeal, Multiset.mem_toFinset.2 h_mem⟩, Finset.mem_attach _ _,
        IsDedekindDomain.HeightOneSpectrum.ext rfl⟩
    have h_supp : Function.mulSupport (fun v : New.FinPlace F ↦
        New.QZChar.abelianLift χ (New.artinAt Gal(New.Ω / F) v (New.ideleAt v (New.principalIdele b)))) ⊆
        (T_α : Set (New.FinPlace F)) := by
      intro v hv
      by_contra hnot
      refine hv ?_
      by_cases hvr : v ∈ S_ram
      · exact h_ram_one v hvr
      · have h_e := h_unram_eval v hvr hα_F
        rw [h_mult_zero v hnot, pow_zero] at h_e
        exact New.QZ.expUnit_eq_one_iff.1 (Units.ext h_e)
    rw [finprod_eq_prod_of_mulSupport_subset _ h_supp, map_prod] at h_exp_one
    have h_coe_prod : (((∏ v ∈ T_α, New.QZ.expUnit (New.QZChar.abelianLift χ
        (New.artinAt Gal(New.Ω / F) v (New.ideleAt v (New.principalIdele b))))) : ℂˣ) : ℂ) =
        ∏ v ∈ T_α, ((New.QZ.expUnit (New.QZChar.abelianLift χ
          (New.artinAt Gal(New.Ω / F) v (New.ideleAt v (New.principalIdele b)))) : ℂˣ) : ℂ) :=
      map_prod (Units.coeHom ℂ) _ _
    rw [h_coe_prod] at h_exp_one
    have h_no_ram (v : New.FinPlace F) (hv : v ∈ T_α) : v ∉ S_ram := by
      intro hvr
      have h_α_mem : α ∈ v.asIdeal := by
        obtain ⟨P, -, hP⟩ := Finset.mem_image.1 hv
        have h_le : Ideal.span {α} ≤ v.asIdeal := by
          rw [← hP]
          exact ((Ideal.mem_normalizedFactors_iff h_span_ne).1 (Multiset.mem_toFinset.1 P.2)).2
        exact h_le (Ideal.mem_span_singleton_self α)
      have h_sub_mem : α - 1 ∈ v.asIdeal := by
        have h_le : m ≤ v.asIdeal :=
          (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hvr)).trans
            (Ideal.pow_le_self (Nat.pos_iff_ne_zero.1 (hk_pos v)))
        exact h_le hmem
      have h_one : (1 : 𝓞 F) ∈ v.asIdeal := by
        have := v.asIdeal.sub_mem h_α_mem h_sub_mem
        simpa using this
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h_one)
    have h_prod_eval : ∏ v ∈ T_α, ((ε v.asIdeal : ℤ) : ℂ) ^ multiplicity v.asIdeal (Ideal.span {α}) = 1 := by
      rw [← h_exp_one]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      exact (h_unram_eval v (h_no_ram v hv) hα_F).symm
    -- Relate `∏ v ∈ T_α, ε v ^ multiplicity v (span {α})` to `ε (span {α})`.
    have h_factor_eq : (∏ v ∈ T_α, v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {α})) = Ideal.span {α} := by
      have h_prod_nf := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors h_span_ne)
      conv_rhs => rw [← h_prod_nf, Finset.prod_multiset_count]
      refine Finset.prod_bij (fun v _ ↦ v.asIdeal) ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨P, -, hP⟩ := Finset.mem_image.1 hv
        rw [← hP]; exact P.2
      · intro v₁ _ v₂ _ h; exact IsDedekindDomain.HeightOneSpectrum.ext h
      · intro P hP
        let v : New.FinPlace F := ⟨P,
          Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P
            (Multiset.mem_toFinset.1 hP)),
          (UniqueFactorizationMonoid.prime_of_normalized_factor P
            (Multiset.mem_toFinset.1 hP)).ne_zero⟩
        exact ⟨v, Finset.mem_image.2 ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
      · intro v _
        congr 1
        have h_irred : Irreducible v.asIdeal := ((Ideal.prime_iff_isPrime v.ne_bot).2 v.isPrime).irreducible
        have h_emult := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors h_irred h_span_ne
        have h_norm : normalize v.asIdeal = v.asIdeal := by simp
        rw [h_norm] at h_emult
        have h_fin : FiniteMultiplicity v.asIdeal (Ideal.span {α}) :=
          finiteMultiplicity_iff_emultiplicity_ne_top.2 (by rw [h_emult]; exact ENat.natCast_ne_top _)
        rw [h_fin.emultiplicity_eq_multiplicity] at h_emult
        exact_mod_cast h_emult
    have h_cast_one : ((ε (Ideal.span {α}) : ℤ) : ℂ) = 1 := by
      rw [← h_factor_eq, map_prod]
      simp only [map_pow, Int.cast_prod, Int.cast_pow]
      exact h_prod_eval
    exact_mod_cast h_cast_one

/-- **Unconditional analytic continuation of `relChar ε e` to ALL `k ≠ 1` (zero `Lib.Tate`)**
via `exists_relSymbol_modulus` and `New.exists_entire_rayHeckeL_ne_zero_of_re_gt`. -/
theorem exists_isDirichletValue_relChar {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E New.Ω] {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hε : IsRelSymbol 1 E ε)
    (e : ℕ) (k : ℂ) :
    ∃ Lc : ℂ, New.IsDirichletValue (fun I ↦ ((relChar ε e I : ℤ) : ℂ)) k Lc := by
  classical
  let F := maximalRealSubfield E
  by_cases he : Even e
  · obtain ⟨m, hm, hm_zero, hm_span⟩ := exists_relSymbol_modulus hε
    let ηc : Ideal (𝓞 F) → ℂ := fun I ↦ if I = ⊥ then 0 else ((ε I : ℤ) : ℂ)
    have hη_le (I : Ideal (𝓞 F)) : ‖ηc I‖ ≤ 1 := by
      by_cases hI : I = ⊥
      · simp [ηc, hI]
      · simp only [ηc, hI, ↓reduceIte]
        have h_val : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → ε I = 0 ∨ ε I = 1 ∨ ε I = -1 := fun I ↦ by
          induction I using UniqueFactorizationMonoid.induction_on_prime with
          | h₁ => intro h; exact absurd rfl h
          | h₂ J hJ => intro _; obtain rfl : J = 1 := isUnit_iff_eq_one.1 hJ; exact Or.inr (Or.inl (map_one ε))
          | h₃ J P hJ hP ih =>
            intro _
            have h1 := hε.apply_prime_mem ⟨P, (Ideal.prime_iff_isPrime hP.ne_zero).1 hP, hP.ne_zero⟩
            rw [map_mul]
            rcases h1 with h | h | h <;> rcases ih hJ with h' | h' | h' <;> simp [h, h']
        rcases h_val I hI with h | h | h <;> simp [h]
    obtain ⟨z, hz⟩ := isDirichletValue_of_rayChar hm (η := ηc)
      (by dsimp only [ηc]; rw [ite_eq_right top_ne_bot, ← Ideal.one_eq_top, map_one, Int.cast_one])
      (fun I J ↦ by
        by_cases hI : I = ⊥
        · simp [ηc, hI]
        · by_cases hJ : J = ⊥
          · simp [ηc, hJ]
          · simp [ηc, hI, hJ])
      (fun I ↦ by
        by_cases hI : I = ⊥
        · simp [ηc, hI]
        · simp only [ηc, hI, ↓reduceIte, Int.cast_eq_zero, false_or]
          exact hm_zero I hI)
      (fun α hα hmem hpos ↦ by
        have hsp : Ideal.span {α} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hα
        simp [ηc, hsp, hm_span α hα hmem hpos])
      hη_le k
    refine ⟨z, hz.congr fun I hI ↦ ?_⟩
    simp [ηc, hI, relChar, he]
  · let ηc : Ideal (𝓞 F) → ℂ := fun I ↦ if I = ⊥ then 0 else 1
    obtain ⟨z, hz⟩ := isDirichletValue_of_rayChar (K := F) (m := ⊤) top_ne_bot (η := ηc)
      (by simp [ηc])
      (fun I J ↦ by
        by_cases hI : I = ⊥
        · simp [ηc, hI]
        · by_cases hJ : J = ⊥
          · simp [ηc, hJ]
          · simp [ηc, hI, hJ])
      (fun I ↦ by by_cases hI : I = ⊥ <;> simp [ηc, hI])
      (fun α hα _ _ ↦ by simp [ηc, mt Ideal.span_singleton_eq_bot.1 hα])
      (fun I ↦ by by_cases hI : I = ⊥ <;> simp [ηc, hI]) k
    refine ⟨z, hz.congr fun I hI ↦ ?_⟩
    simp [ηc, hI, relChar, he]

/-- Extract the narrow ray-class characters twisting `classCoeff ℓ η b p` at a common nonzero
modulus `m` with `I ⊔ m = ⊤ ↔ η I ≠ 0`. -/
theorem exists_layer_rayClassCharacter {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E New.Ω] {ℓ : ℕ} [New.ThePrime ℓ] {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol ℓ E η) (b : ℕ) :
    ∃ (m : Ideal (𝓞 (maximalRealSubfield E))) (_ : m ≠ ⊥),
      (∀ I : Ideal (𝓞 (maximalRealSubfield E)), I ≠ ⊥ → (I ⊔ m = ⊤ ↔ η I ≠ 0)) ∧
      ∀ (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ),
        ∃ ρ : DedekindZetaZeroFree.RayClassCharacter (maximalRealSubfield E) m,
          ∀ I, ρ I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0
            else χ (Ideal.absNorm I : ZMod (ℓ ^ b)) * ((η I : ℤ) : ℂ) ^ a := by
  classical
  let F := maximalRealSubfield E
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b h_prime.ne_zero⟩
  obtain ⟨ε, hε⟩ := exists_isRelSymbol E 1
  obtain ⟨m_ε, hm_ε, hm_ε_zero, hm_ε_span⟩ := exists_relSymbol_modulus hε
  set q : ℕ := ℓ ^ max b 1 with hq_def
  have hq_ne : q ≠ 0 := pow_ne_zero _ h_prime.ne_zero
  have : NeZero q := ⟨hq_ne⟩
  let m_q : Ideal (𝓞 F) := Ideal.span {(q : 𝓞 F)}
  have hm_q : m_q ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 hq_ne)
  let m : Ideal (𝓞 F) := m_q * m_ε
  have hm : m ≠ ⊥ := mul_ne_zero hm_q hm_ε
  -- For `I ≠ ⊥`, `I ⊔ m = ⊤ ↔ η I ≠ 0`.
  have h_sup_iff (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : I ⊔ m = ⊤ ↔ η I ≠ 0 := by
    rw [show m = m_q * m_ε from rfl, ← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff,
      Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_iff_sup_eq,
      sup_span_natCast_eq_top_iff_notMem hI]
    have h_eps : I ⊔ m_ε = ⊤ ↔ ε I ≠ 0 :=
      not_iff_not.1 (by simpa using (hm_ε_zero I hI).symm)
    rw [h_eps]
    have hq_mem_iff (v : New.FinPlace F) : (q : 𝓞 F) ∈ v.asIdeal ↔ (ℓ : 𝓞 F) ∈ v.asIdeal := by
      rw [hq_def, Nat.cast_pow]
      exact ⟨fun h ↦ v.isPrime.mem_of_pow_mem _ h,
        fun h ↦ Ideal.pow_mem_of_mem _ h _ (le_max_right b 1)⟩
    constructor
    · suffices ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
          ((∀ v : New.FinPlace F, (q : 𝓞 F) ∈ v.asIdeal → ¬v.asIdeal ∣ I) ∧ ε I ≠ 0) → η I ≠ 0 from
        this I hI
      intro I
      induction I using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ J hJ => intro _ _; obtain rfl : J = 1 := isUnit_iff_eq_one.1 hJ; rw [map_one]; exact one_ne_zero
      | h₃ J P hJ hP ih =>
        rintro _ ⟨h_no_ℓ, hεI⟩
        have hP_bot : P ≠ ⊥ := hP.ne_zero
        have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_bot).1 hP
        let v : New.FinPlace F := ⟨P, hP_prime, hP_bot⟩
        have hv_l : (ℓ : 𝓞 F) ∉ v.asIdeal := fun h ↦
          h_no_ℓ v ((hq_mem_iff v).2 h) (dvd_mul_right P J)
        rw [map_mul] at hεI ⊢
        refine mul_ne_zero ?_ (ih hJ ⟨fun u hu hd ↦ h_no_ℓ u hu (hd.mul_left P),
          right_ne_zero_of_mul hεI⟩)
        rw [hη.apply_eq_of_notMem hε v hv_l]
        exact left_ne_zero_of_mul hεI
    · suffices ∀ I : Ideal (𝓞 F), I ≠ ⊥ → η I ≠ 0 →
          (∀ v : New.FinPlace F, (q : 𝓞 F) ∈ v.asIdeal → ¬v.asIdeal ∣ I) ∧ ε I ≠ 0 from
        this I hI
      intro I
      induction I using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ J hJ =>
        intro _ _
        obtain rfl : J = 1 := isUnit_iff_eq_one.1 hJ
        refine ⟨fun v _ hd ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
          ((Ideal.dvd_iff_le.1 hd) (by simp))), ?_⟩
        rw [map_one]; exact one_ne_zero
      | h₃ J P hJ hP ih =>
        intro _ hηI
        have hP_bot : P ≠ ⊥ := hP.ne_zero
        have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_bot).1 hP
        let v : New.FinPlace F := ⟨P, hP_prime, hP_bot⟩
        rw [map_mul] at hηI
        obtain ⟨ih1, ih2⟩ := ih hJ (right_ne_zero_of_mul hηI)
        have hP_ne : η P ≠ 0 := left_ne_zero_of_mul hηI
        have hv_l : (ℓ : 𝓞 F) ∉ v.asIdeal := fun h ↦ hP_ne (hη.apply_of_dvd v h)
        refine ⟨fun u hu hd ↦ ?_, ?_⟩
        · rcases u.isPrime.mul_le.1 (Ideal.dvd_iff_le.1 hd) with hPu | hJu
          · have h_eq : P = u.asIdeal := (hP_prime.isMaximal hP_bot).eq_of_le u.isPrime.ne_top hPu
            refine hv_l ?_
            change (ℓ : 𝓞 F) ∈ P
            rw [h_eq]
            exact (hq_mem_iff u).1 hu
          · exact ih1 u hu (Ideal.dvd_iff_le.2 hJu)
        · rw [map_mul]
          refine mul_ne_zero ?_ ih2
          rw [← hη.apply_eq_of_notMem hε v hv_l]
          exact hP_ne
  refine ⟨m, hm, h_sup_iff, fun χ a ↦ ?_⟩
  let c (I : Ideal (𝓞 F)) : ℂ :=
    if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0 else χ (Ideal.absNorm I : ZMod (ℓ ^ b)) * ((η I : ℤ) : ℂ) ^ a
  refine ⟨{
    toFun := c
    map_top' := by
      have hnot : ¬((⊤ : Ideal (𝓞 F)) = ⊥ ∨ (⊤ : Ideal (𝓞 F)) ⊔ m ≠ ⊤) := by simp
      dsimp only [c]
      rw [ite_eq_right hnot, Ideal.absNorm_top, Nat.cast_one, map_one, ← Ideal.one_eq_top, map_one,
        Int.cast_one, one_pow, mul_one]
    map_mul' := by
      intro I J
      by_cases hI : I = ⊥ ∨ I ⊔ m ≠ ⊤
      · have hIJ : I * J = ⊥ ∨ (I * J) ⊔ m ≠ ⊤ := by
          rcases hI with rfl | hne
          · exact Or.inl (by simp)
          · right; intro hsup
            exact hne (Ideal.isCoprime_iff_sup_eq.1 (IsCoprime.mul_left_iff.1
              (Ideal.isCoprime_iff_sup_eq.2 hsup)).1)
        simp only [c, hI, hIJ, ↓reduceIte, zero_mul]
      · by_cases hJ : J = ⊥ ∨ J ⊔ m ≠ ⊤
        · have hIJ : I * J = ⊥ ∨ (I * J) ⊔ m ≠ ⊤ := by
            rcases hJ with rfl | hne
            · exact Or.inl (by simp)
            · right; intro hsup
              exact hne (Ideal.isCoprime_iff_sup_eq.1 (IsCoprime.mul_left_iff.1
                (Ideal.isCoprime_iff_sup_eq.2 hsup)).2)
          simp only [c, hJ, hIJ, ↓reduceIte, mul_zero]
        · push Not at hI hJ
          have hIJ : ¬(I * J = ⊥ ∨ (I * J) ⊔ m ≠ ⊤) := by
            push Not
            exact ⟨mul_ne_zero hI.1 hJ.1, Ideal.isCoprime_iff_sup_eq.1
              ((Ideal.isCoprime_iff_sup_eq.2 hI.2).mul_left (Ideal.isCoprime_iff_sup_eq.2 hJ.2))⟩
          simp only [c, hIJ, ↓reduceIte, not_or.2 ⟨hI.1, not_not.2 hI.2⟩,
            not_or.2 ⟨hJ.1, not_not.2 hJ.2⟩, map_mul, Nat.cast_mul, Int.cast_mul, mul_pow]
          ring
    eq_zero_iff' := by
      intro I
      by_cases hI : I = ⊥ ∨ I ⊔ m ≠ ⊤
      · simp [c, hI]
      · simp only [c, hI, ↓reduceIte, mul_eq_zero, pow_eq_zero_iff', Int.cast_eq_zero, iff_false]
        push Not at hI
        have hηI : η I ≠ 0 := (h_sup_iff I hI.1).1 hI.2
        obtain ⟨pI, hpI₁, -⟩ := hη.exists_class_of_ne_zero b hI.1 hηI
        have hχ_ne : χ (Ideal.absNorm I : ZMod (ℓ ^ b)) ≠ 0 := by
          rw [← hpI₁]
          intro h0
          have h1 : χ (pI.1 : ZMod (ℓ ^ b)) * χ ((pI.1⁻¹ : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = 1 := by
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
          rw [h0, zero_mul] at h1
          exact zero_ne_one h1
        exact not_or.2 ⟨hχ_ne, fun h ↦ hηI h.1⟩
    map_span' := by
      intro α hα hmem hpos
      have hsp_ne : Ideal.span {α} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hα
      have h_sup_sp : Ideal.span {α} ⊔ m = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        have h1 : (1 : 𝓞 F) = α - (α - 1) := by ring
        rw [h1]
        exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self α))
          (Ideal.mem_sup_right hmem)
      have h_not : ¬(Ideal.span {α} = ⊥ ∨ Ideal.span {α} ⊔ m ≠ ⊤) := by simp [hsp_ne, h_sup_sp]
      simp only [c, h_not, ↓reduceIte]
      have h_mε : α - 1 ∈ m_ε := Ideal.mul_le_right hmem
      have h_mq : α - 1 ∈ m_q := Ideal.mul_le_left hmem
      have h_mlb : α - 1 ∈ Ideal.span {((ℓ ^ b : ℕ) : 𝓞 F)} := by
        obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.1 h_mq
        have hd : ℓ ^ b ∣ q := pow_dvd_pow ℓ (le_max_left b 1)
        obtain ⟨r, hr⟩ := hd
        refine Ideal.mem_span_singleton.2 ⟨(r : 𝓞 F) * β, ?_⟩
        rw [hβ, hr, Nat.cast_mul]; ring
      have h_norm_pos : 0 < Algebra.norm ℤ α := norm_int_pos_of_totallyReal_pos hpos
      have h_norm_mod : ((Algebra.norm ℤ α : ℤ) : ZMod (ℓ ^ b)) = 1 :=
        norm_int_cast_zmod_eq_one_of_sub_mem h_mlb
      have h_absNorm_mod : ((Ideal.span {α}).absNorm : ZMod (ℓ ^ b)) = 1 := by
        rw [Ideal.absNorm_span_singleton]
        have h1 : (((Algebra.norm ℤ α).natAbs : ℤ) : ZMod (ℓ ^ b)) = 1 := by
          rw [Int.natAbs_of_nonneg h_norm_pos.le]; exact h_norm_mod
        simpa using h1
      have h_η_eq : η (Ideal.span {α}) = 1 := by
        have h_eq_ε : η (Ideal.span {α}) = ε (Ideal.span {α}) := by
          have h_no_ℓ : ∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal → ¬v.asIdeal ∣ Ideal.span {α} := by
            intro v hvl hdvd
            have hαv : α ∈ v.asIdeal := (Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self α)
            have hqv : (q : 𝓞 F) ∈ v.asIdeal := by
              rw [hq_def, Nat.cast_pow]; exact Ideal.pow_mem_of_mem _ hvl _ (le_max_right b 1)
            have hsubv : α - 1 ∈ v.asIdeal := ((Ideal.span_singleton_le_iff_mem _).2 hqv) h_mq
            have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by simpa using v.asIdeal.sub_mem hαv hsubv
            exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
          suffices ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
              (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal → ¬v.asIdeal ∣ I) → η I = ε I from
            this (Ideal.span {α}) hsp_ne h_no_ℓ
          intro I
          induction I using UniqueFactorizationMonoid.induction_on_prime with
          | h₁ => intro h; exact absurd rfl h
          | h₂ J hJ => intro _ _; obtain rfl : J = 1 := isUnit_iff_eq_one.1 hJ; rw [map_one, map_one]
          | h₃ J P hJ hP ih =>
            intro _ h_no
            let v : New.FinPlace F := ⟨P, (Ideal.prime_iff_isPrime hP.ne_zero).1 hP, hP.ne_zero⟩
            have hv_l : (ℓ : 𝓞 F) ∉ v.asIdeal := fun h ↦ h_no v h (dvd_mul_right P J)
            rw [map_mul, map_mul, hη.apply_eq_of_notMem hε v hv_l,
              ih hJ (fun u hu hd ↦ h_no u hu (hd.mul_left P))]
        rw [h_eq_ε, hm_ε_span α hα h_mε hpos]
      rw [h_absNorm_mod, map_one, h_η_eq, Int.cast_one, one_pow, mul_one]
  }, fun _ ↦ rfl⟩

/-- **Unconditional analytic continuation of `classCoeff ℓ η b p` to ALL `k : ℂ` (zero `Lib.Tate`)**
via `exists_layer_rayClassCharacter`, `DirichletCharacter.sum_char_inv_mul_char_eq`, and
`New.exists_entire_rayHeckeL_ne_zero_of_re_gt`. -/
theorem exists_isDirichletValue_classCoeff {E : Type} [Field E] [NumberField E] [IsCMField E]
    [Algebra E New.Ω] {ℓ : ℕ} [New.ThePrime ℓ] {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol ℓ E η) (b : ℕ) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) (k : ℂ) :
    ∃ z : ℂ, New.IsDirichletValue (classCoeff ℓ η b p) k z := by
  classical
  let F := maximalRealSubfield E
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b h_prime.ne_zero⟩
  obtain ⟨m, hm, h_sup_iff, hρ⟩ := exists_layer_rayClassCharacter hη b
  let c (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ) (I : Ideal (𝓞 F)) : ℂ :=
    if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0 else χ (Ideal.absNorm I : ZMod (ℓ ^ b)) * ((η I : ℤ) : ℂ) ^ a
  have hc_val (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ) :
      ∃ z : ℂ, New.IsDirichletValue (c χ a) k z := by
    obtain ⟨ρ, hρ_eq⟩ := hρ χ a
    have hρ_fun : (ρ : Ideal (𝓞 F) → ℂ) = c χ a := funext hρ_eq
    rw [← hρ_fun]
    refine isDirichletValue_of_rayChar hm ρ.map_top' ρ.map_mul' ρ.eq_zero_iff' ρ.map_span' ?_ k
    intro I
    rw [hρ_eq I]
    by_cases hI : I = ⊥ ∨ I ⊔ m ≠ ⊤
    · simp [hI]
    · simp only [hI, ↓reduceIte, norm_mul, norm_pow]
      push Not at hI
      have hηI : η I ≠ 0 := (h_sup_iff I hI.1).1 hI.2
      obtain ⟨pI, -, hpI₂⟩ := hη.exists_class_of_ne_zero b hI.1 hηI
      have hη_abs : ‖((η I : ℤ) : ℂ)‖ = 1 := by
        rw [← hpI₂]
        rcases Int.units_eq_one_or pI.2 with h | h <;> simp [h]
      rw [hη_abs, one_pow, mul_one]
      exact χ.norm_le_one _
  choose zc hzc using hc_val
  -- Combine by character orthogonality on `(ZMod (ℓ ^ b))ˣ × ℤˣ`.
  have h_sum_val := (IsDirichletValue.sum (Finset.univ : Finset (DirichletCharacter ℂ (ℓ ^ b)))
    fun χ _ ↦ IsDirichletValue.sum (Finset.range 2) fun a _ ↦
      (hzc χ a).const_mul ((χ ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)))⁻¹ *
        (((p.2 : ℤˣ) : ℤ) : ℂ) ^ a)).const_mul (2 * ((ℓ ^ b).totient : ℂ))⁻¹
  refine ⟨_, h_sum_val.congr fun I hI ↦ ?_⟩
  by_cases hηI : η I = 0
  · have h_sup : I ⊔ m ≠ ⊤ := fun hs ↦ ((h_sup_iff I hI).1 hs) hηI
    have h_lhs : classCoeff ℓ η b p I = 0 := by simp [classCoeff, hηI, (Units.ne_zero p.2).symm]
    rw [h_lhs]
    have h_c0 (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ) : c χ a I = 0 := by simp [c, h_sup]
    simp [h_c0]
  · have h_sup : I ⊔ m = ⊤ := (h_sup_iff I hI).2 hηI
    have h_not : ¬(I = ⊥ ∨ I ⊔ m ≠ ⊤) := by simp [hI, h_sup]
    obtain ⟨pI, -, hpI₂⟩ := hη.exists_class_of_ne_zero b hI hηI
    have hs : η I = 1 ∨ η I = -1 := by
      rw [← hpI₂]
      rcases Int.units_eq_one_or pI.2 with h | h <;> simp [h]
    have hφ_ne : (((ℓ ^ b).totient : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.totient_pos.2 (NeZero.pos (ℓ ^ b))).ne'
    have h_inv_chi (χ : DirichletCharacter ℂ (ℓ ^ b)) :
        (χ ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)))⁻¹ =
          χ (((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b))⁻¹) := by
      rw [ZMod.inv_coe_unit]
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have h_orth :
        ∑ χ : DirichletCharacter ℂ (ℓ ^ b),
          (χ ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)))⁻¹ * χ (Ideal.absNorm I : ZMod (ℓ ^ b)) =
        if (Ideal.absNorm I : ZMod (ℓ ^ b)) = ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) then
          ((ℓ ^ b).totient : ℂ) else 0 := by
      simp_rw [h_inv_chi]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ p.1.isUnit (Ideal.absNorm I : ZMod (ℓ ^ b))]
      simp only [eq_comm]
    have h_factor :
        ∑ χ : DirichletCharacter ℂ (ℓ ^ b), ∑ a ∈ Finset.range 2,
          (χ ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)))⁻¹ * (((p.2 : ℤˣ) : ℤ) : ℂ) ^ a * c χ a I =
        (∑ χ : DirichletCharacter ℂ (ℓ ^ b),
          (χ ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)))⁻¹ * χ (Ideal.absNorm I : ZMod (ℓ ^ b))) *
          (1 + (((p.2 : ℤˣ) : ℤ) : ℂ) * ((η I : ℤ) : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      simp only [c, h_not, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ring
    rw [h_factor, h_orth]
    unfold classCoeff
    by_cases hn : (Ideal.absNorm I : ZMod (ℓ ^ b)) = ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b))
    · rcases Int.units_eq_one_or p.2 with h2 | h2 <;> rcases hs with h1 | h1
      · simp only [h2, h1, Units.val_one, hn, ite_true, Int.cast_one]
        field_simp; norm_num
      · simp [h2, h1, hn]
      · simp [h2, h1, hn]
      · simp only [h2, h1, Units.val_neg, Units.val_one, hn, ite_true, Int.cast_neg, Int.cast_one]
        field_simp; norm_num
    · simp [hn]

end AnalyticContinuation

/-! ## M2 Wave 3B: Unconditional nonvanishing and polynomial bound of `L(-e, relChar ε e)` via the Dedekind zeta functional equation (zero `Lib.Tate`, zero Gauss sums) -/

section NegativeIntegerLValues

open NumberField Finset

/-- Completed Dedekind zeta function with self-dual functional equation `Λ s = Λ (1 - s)` for ANY
number field `K`, directly from `DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair`. -/
private lemma exists_completedDedekindZeta_fe (K : Type) [Field K] [NumberField K] :
    ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ {s | s ≠ 0 ∧ s ≠ 1} ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)) ∧
      ∀ s : ℂ, 1 < s.re →
        Λ s = ((|(discr K : ℤ)| : ℤ) : ℂ) ^ (s / 2) *
          Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
          Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K *
          NumberField.dedekindZeta K s := by
  set P := DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K
  have hk : P.k = 1 := rfl
  refine ⟨P.Λ, DedekindZetaZeroFree.Hecke.weakFEPair_differentiableOn_weightOne P hk,
    fun s hs0 hs1 ↦ DedekindZetaZeroFree.Hecke.weakFEPair_selfDual_reflection P hk
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K)
      (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K) s hs0 hs1,
    fun s hs ↦ ?_⟩
  have hM := P.hasMellin (s := s) (by simpa [hk] using hs)
  have hZ := DedekindZetaZeroFree.AbelianQuotient.Theta.hasMellin_mixedThetaPair K hs
  have hΛ : P.Λ s = DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s *
      NumberField.dedekindZeta K s := hM.2.symm.trans hZ.2
  rw [hΛ]
  simp [DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor, mul_assoc]

/-- Legendre duplication in `Gammaℝ` / `Gammaℂ` form: `Gammaℝ s * Gammaℝ (s + 1) = Gammaℂ s`. -/
private lemma gammaR_mul_gammaR_add_one (s : ℂ) :
    Complex.Gammaℝ s * Complex.Gammaℝ (s + 1) = Complex.Gammaℂ s := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, Complex.Gammaℂ_def]
  have h_dup := Complex.Gamma_mul_Gamma_add_half (s / 2)
  have h2s : 2 * (s / 2) = s := by ring
  have hs1 : (s + 1) / 2 = s / 2 + 1 / 2 := by ring
  rw [h2s] at h_dup
  rw [hs1]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have h_pi_pow : (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2) * (Real.pi : ℂ) ^ ((1 : ℂ) / 2) =
      (Real.pi : ℂ) ^ (-s) := by
    rw [← Complex.cpow_add _ _ hpi_ne, ← Complex.cpow_add _ _ hpi_ne]
    congr 1; ring
  have h_sqrt_pi : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    simp
  have h_two_pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + -s by ring, Complex.cpow_add _ _ h2_ne, Complex.cpow_one]
  have h_2pi : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
    rw [← Complex.ofReal_ofNat, Complex.mul_cpow_ofReal_nonneg (by positivity) Real.pi_pos.le]
  calc (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
        ((Real.pi : ℂ) ^ (-(s + 1) / 2) * Complex.Gamma (s / 2 + 1 / 2))
      = (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2) *
          (Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)) := by ring
    _ = (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2) *
          (Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.sqrt Real.pi : ℝ)) := by rw [h_dup]
    _ = ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2) * (Real.pi : ℂ) ^ ((1 : ℂ) / 2)) *
          (2 * (2 : ℂ) ^ (-s)) * Complex.Gamma s := by rw [h_sqrt_pi, h_two_pow]; ring
    _ = 2 * ((2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s)) * Complex.Gamma s := by rw [h_pi_pow]; ring
    _ = 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s := by rw [← h_2pi]

/-- For every number field `K` and integer `n ≥ 2`, `1 ≤ (dedekindZeta K n).re` and
`‖dedekindZeta K n‖ ≤ exp (2 * [K : ℚ])`. -/
private lemma dedekindZeta_natCast_bounds (K : Type) [Field K] [NumberField K] {n : ℕ}
    (hn : 2 ≤ n) :
    1 ≤ (NumberField.dedekindZeta K (n : ℂ)).re ∧
      ‖NumberField.dedekindZeta K (n : ℂ)‖ ≤ Real.exp (2 * (Module.finrank ℚ K : ℝ)) := by
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h_sum_r := New.hasSum_eulerProd (K := K) (s := (n : ℝ)) 1 (fun _ ↦ by simp) hn_gt1
  have h_zeta_eq : NumberField.dedekindZeta K (n : ℂ) = New.eulerProd (K := K) (fun _ ↦ 1) (n : ℝ) := by
    have h1 := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower K (s := (n : ℂ))
      (by simpa using hn_gt1)
    have h2 : HasSum (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℂ) ^ (-(n : ℂ)))
        (New.eulerProd (K := K) (fun _ ↦ 1) (n : ℝ)) := by
      simpa using h_sum_r
    refine (h1.congr_fun fun I ↦ ?_).unique h2
    by_cases hI : I = ⊥
    · subst hI
      have hn0 : -(n : ℂ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))
      simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, Ideal.absNorm_bot,
        Complex.zero_cpow hn0]
    · simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, hI]
  rw [h_zeta_eq]
  constructor
  · have h_re := Complex.reCLM.hasSum h_sum_r
    have h_term_nn (I : Ideal (𝓞 K)) : 0 ≤ ((1 : Ideal (𝓞 K) →* ℂ) I * (Ideal.absNorm I : ℂ) ^ (-((n : ℝ) : ℂ))).re := by
      rw [MonoidHom.one_apply, one_mul]
      by_cases hI : I = ⊥
      · subst hI
        have hn0 : -(n : ℂ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 (by omega))
        simp [Ideal.absNorm_bot, Complex.zero_cpow hn0]
      · have hI_pos : (0 : ℝ) < Ideal.absNorm I :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hI))
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hI_pos.le,
          Complex.ofReal_re]
        positivity
    have h_top : ((1 : Ideal (𝓞 K) →* ℂ) (⊤ : Ideal (𝓞 K)) *
        (Ideal.absNorm (⊤ : Ideal (𝓞 K)) : ℂ) ^ (-((n : ℝ) : ℂ))).re = 1 := by
      rw [MonoidHom.one_apply, one_mul, Ideal.absNorm_top]
      simp
    have h_le := le_hasSum h_re (⊤ : Ideal (𝓞 K)) fun I _ ↦ h_term_nn I
    simpa [h_top] using h_le
  · rw [New.eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (fun _ ↦ by simp) hn_gt1, Complex.norm_exp,
      Complex.neg_re]
    refine Real.exp_le_exp.2 ?_
    have h_summ : Summable (fun v : New.FinPlace K ↦ Complex.log (1 + -(1 * (v.q : ℂ) ^ (-((n : ℝ) : ℂ))))) :=
      (New.eulerProd_eq_exp (K := K) (fun _ ↦ by simp) hn_gt1).2.1
    have h_re_sum : HasSum (fun v : New.FinPlace K ↦
        -(Complex.log (1 + -(1 * (v.q : ℂ) ^ (-((n : ℝ) : ℂ))))).re)
        (-(∑' v : New.FinPlace K, Complex.log (1 + -(1 * (v.q : ℂ) ^ (-((n : ℝ) : ℂ))))).re) :=
      (Complex.reCLM.hasSum h_summ.hasSum).neg
    refine le_of_tendsto h_re_sum (Filter.Eventually.of_forall fun u ↦ ?_)
    have h_each (v : New.FinPlace K) :
        -(Complex.log (1 + -(1 * (v.q : ℂ) ^ (-((n : ℝ) : ℂ))))).re ≤ 2 * (v.q.minFac ^ 2 : ℝ)⁻¹ := by
      have hq2 : (2 : ℝ) ≤ v.q := mod_cast v.one_lt_q
      have hq_pos : (0 : ℝ) < v.q := by linarith
      have hx_le : (v.q : ℝ) ^ (-(n : ℝ)) ≤ (v.q.minFac ^ 2 : ℝ)⁻¹ := by
        have h1 : (v.q : ℝ) ^ (-(n : ℝ)) ≤ (v.q : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast (show -(n : ℤ) ≤ -2 by omega))
        have h2 : (v.q : ℝ) ^ (-(2 : ℝ)) = ((v.q : ℝ) ^ 2)⁻¹ := by
          rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq_pos.le, Real.rpow_natCast]
        have hmf : (v.q.minFac : ℝ) ≤ (v.q : ℝ) :=
          mod_cast Nat.minFac_le (Nat.pos_of_ne_zero v.q_ne_zero)
        have hmf_pos : (0 : ℝ) < v.q.minFac := mod_cast (Nat.minFac_prime v.one_lt_q.ne').pos
        rw [h2] at h1
        exact h1.trans (inv_anti₀ (by positivity) (by gcongr))
      have hx_le_half : (v.q : ℝ) ^ (-(n : ℝ)) ≤ 1 / 2 := by
        have hmf2 : (2 : ℝ) ≤ v.q.minFac := mod_cast (Nat.minFac_prime v.one_lt_q.ne').two_le
        have h4 : (4 : ℝ) ≤ (v.q.minFac : ℝ) ^ 2 := by nlinarith
        have hinv : ((v.q.minFac : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
        linarith
      have h_real_arg : (1 + -(1 * (v.q : ℂ) ^ (-((n : ℝ) : ℂ)))) =
          ((1 - (v.q : ℝ) ^ (-(n : ℝ)) : ℝ) : ℂ) := by
        rw [one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow hq_pos.le]
        push_cast; ring
      have h_pos_arg : 0 < 1 - (v.q : ℝ) ^ (-(n : ℝ)) := by linarith
      rw [h_real_arg, ← Complex.ofReal_log h_pos_arg.le, Complex.ofReal_re]
      have h_log : -Real.log (1 - (v.q : ℝ) ^ (-(n : ℝ))) ≤ 2 * (v.q : ℝ) ^ (-(n : ℝ)) := by
        rw [← Real.log_inv]
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 h_pos_arg)
        have h2 : (1 - (v.q : ℝ) ^ (-(n : ℝ)))⁻¹ - 1 ≤ 2 * (v.q : ℝ) ^ (-(n : ℝ)) := by
          rw [inv_eq_one_div, div_sub_one h_pos_arg.ne', div_le_iff₀ h_pos_arg]
          have hx_nn : 0 ≤ (v.q : ℝ) ^ (-(n : ℝ)) := Real.rpow_nonneg hq_pos.le _
          nlinarith
        linarith
      linarith
    calc ∑ v ∈ u, -(Complex.log (1 + -(1 * (v.q : ℂ) ^ (-((n : ℝ) : ℂ))))).re
        ≤ ∑ v ∈ u, 2 * (v.q.minFac ^ 2 : ℝ)⁻¹ := Finset.sum_le_sum fun v _ ↦ h_each v
      _ = 2 * ∑ v ∈ u, (v.q.minFac ^ 2 : ℝ)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ 2 * (Module.finrank ℚ K : ℝ) :=
          mul_le_mul_of_nonneg_left (New.sum_inv_minFac_sq_le_finrank u) (by norm_num)

/-- **Artin factorization `ζ_E(s) = ζ_{E^+}(s) · L(s, ε)` for real `s > 1`** (zero `Lib.Tate`). -/
private lemma dedekindZeta_eq_mul_eulerProd_relSymbol {E : Type} [Field E] [NumberField E]
    [IsCMField E] {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hε : IsRelSymbol 1 E ε)
    {s : ℝ} (hs : 1 < s) :
    NumberField.dedekindZeta E (s : ℂ) =
      NumberField.dedekindZeta (maximalRealSubfield E) (s : ℂ) *
        New.eulerProd (K := maximalRealSubfield E) (fun v ↦ ((ε v.asIdeal : ℤ) : ℂ)) s := by
  classical
  let F := maximalRealSubfield E
  have hζ (K : Type) [Field K] [NumberField K] :
      NumberField.dedekindZeta K (s : ℂ) = New.eulerProd (K := K) (fun _ ↦ 1) s := by
    have h1 := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower K (s := (s : ℂ))
      (by simpa using hs)
    have h2 : HasSum (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℂ) ^ (-(s : ℂ)))
        (New.eulerProd (K := K) (fun _ ↦ 1) s) := by
      simpa using New.hasSum_eulerProd (K := K) (s := s) 1 (fun _ ↦ by simp) hs
    refine (h1.congr_fun fun I ↦ ?_).unique h2
    by_cases hI : I = ⊥
    · subst hI
      have hs0 : -(s : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (by linarith))
      simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, Ideal.absNorm_bot,
        Complex.zero_cpow hs0]
    · simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, hI]
  have hε_norm (v : New.FinPlace F) : ‖((ε v.asIdeal : ℤ) : ℂ)‖ ≤ 1 := by
    rcases hε.apply_prime_mem v with h | h | h <;> rw [h] <;> simp
  rw [hζ E, hζ F,
    New.eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (K := E) (fun _ ↦ by simp) hs,
    New.eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (K := F) (fun _ ↦ by simp) hs,
    New.eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (K := F) hε_norm hs,
    ← Complex.exp_add]
  congr 1
  have h_sumE : Summable (fun w : New.FinPlace E ↦ Complex.log (1 + -(1 * (w.q : ℂ) ^ (-(s : ℂ))))) :=
    (New.eulerProd_eq_exp (K := E) (fun _ ↦ by simp) hs).2.1
  have h_sumF1 : Summable (fun v : New.FinPlace F ↦ Complex.log (1 + -(1 * (v.q : ℂ) ^ (-(s : ℂ))))) :=
    (New.eulerProd_eq_exp (K := F) (fun _ ↦ by simp) hs).2.1
  have h_sumFε : Summable (fun v : New.FinPlace F ↦
      Complex.log (1 + -(((ε v.asIdeal : ℤ) : ℂ) * (v.q : ℂ) ^ (-(s : ℂ))))) :=
    (New.eulerProd_eq_exp (K := F) hε_norm hs).2.1
  rw [← neg_add, ← h_sumF1.tsum_add h_sumFε]
  congr 1
  have h_fiber := (h_sumE.hasSum.tsum_fiberwise (fun w : New.FinPlace E ↦ w.below F)).tsum_eq
  rw [← h_fiber]
  refine tsum_congr fun v ↦ ?_
  obtain ⟨w₀, hw₀⟩ := FinPlace.comap_surjective (algebraMap F E) v
  change w₀.below F = v at hw₀
  have hq_pos : (0 : ℝ) < v.q := mod_cast (Nat.pos_of_ne_zero v.q_ne_zero)
  have hq_pow_lt1 : (v.q : ℝ) ^ (-s) < 1 := by
    have hq1 : (1 : ℝ) < v.q := mod_cast v.one_lt_q
    rw [Real.rpow_neg hq_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq1 (by linarith))
  have h_star_below : (star w₀).below F = v := by
    rw [← hw₀]
    ext y
    change algebraMap (𝓞 F) (𝓞 E) y ∈ (star w₀).asIdeal ↔ _
    rw [New.mem_star_place]
    have h_st : star (algebraMap (𝓞 F) (𝓞 E) y) = algebraMap (𝓞 F) (𝓞 E) y :=
      Subtype.ext (New.mem_maximalRealSubfield_iff_star_eq.1 (y : F).2)
    rw [h_st]; rfl
  by_cases h_split : star w₀ ≠ w₀
  · have hε1 : ε v.asIdeal = 1 := by
      rw [← hw₀]; exact hε.apply_of_split w₀ (natCast_one_notMem _) h_split
    have hq_eq : w₀.q = v.q := by
      have : w₀.asIdeal.LiesOver v.asIdeal := ⟨congrArg (·.asIdeal) hw₀.symm⟩
      have h_main := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E)
        (E ≃ₐ[F] E)
      rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w₀.asIdeal (E ≃ₐ[F] E),
        IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two] at h_main
      have h_fin : (v.asIdeal.primesOver (𝓞 E)).Finite :=
        Set.finite_of_ncard_ne_zero (fun h0 ↦ by simp [h0] at h_main)
      have h2_le : 2 ≤ (v.asIdeal.primesOver (𝓞 E)).ncard := by
        have h_ne_id : w₀.asIdeal ≠ (star w₀).asIdeal := fun h ↦
          h_split (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
        rw [← Set.ncard_pair h_ne_id]
        refine Set.ncard_le_ncard (fun P hP ↦ ?_) h_fin
        rcases hP with rfl | rfl
        · exact ⟨w₀.isPrime, ⟨congrArg (·.asIdeal) hw₀.symm⟩⟩
        · exact ⟨(star w₀).isPrime, ⟨congrArg (·.asIdeal) h_star_below.symm⟩⟩
      have hf1 : w₀.asIdeal.inertiaDeg (𝓞 F) = 1 := by
        have hf_pos : 0 < w₀.asIdeal.inertiaDeg (𝓞 F) := w₀.asIdeal.inertiaDeg_pos (𝓞 F)
        have he_pos : 0 < v.asIdeal.ramificationIdxIn (𝓞 E) := by
          rcases Nat.eq_zero_or_pos (v.asIdeal.ramificationIdxIn (𝓞 E)) with h0 | hp
          · simp [h0] at h_main
          · exact hp
        have h_bc : v.asIdeal.ramificationIdxIn (𝓞 E) * w₀.asIdeal.inertiaDeg (𝓞 F) = 1 := by
          have h_bc_pos : 0 < v.asIdeal.ramificationIdxIn (𝓞 E) * w₀.asIdeal.inertiaDeg (𝓞 F) :=
            Nat.mul_pos he_pos hf_pos
          nlinarith
        nlinarith
      simpa [hf1] using (v.asIdeal.absNorm_pow_inertiaDeg w₀.asIdeal).symm
    let w1 : (fun w : New.FinPlace E ↦ w.below F) ⁻¹' {v} := ⟨w₀, hw₀⟩
    let w2 : (fun w : New.FinPlace E ↦ w.below F) ⁻¹' {v} := ⟨star w₀, h_star_below⟩
    have h_ne_sub : w1 ≠ w2 := fun h ↦ h_split (congrArg Subtype.val h).symm
    have h_tsum : (∑' w : (fun w : New.FinPlace E ↦ w.below F) ⁻¹' {v},
        Complex.log (1 + -(1 * ((w : New.FinPlace E).q : ℂ) ^ (-(s : ℂ))))) =
        ∑ w ∈ ({w1, w2} : Finset _),
          Complex.log (1 + -(1 * ((w : New.FinPlace E).q : ℂ) ^ (-(s : ℂ)))) := by
      refine tsum_eq_sum fun ⟨w, hw⟩ hmem ↦ False.elim (hmem ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton, w1, w2]
      rcases eq_or_eq_star_of_below_eq (hw.trans hw₀.symm) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [h_tsum, Finset.sum_pair h_ne_sub]
    simp [w1, w2, hq_eq, hε1, New.q_star]
  · rw [not_not] at h_split
    let w1 : (fun w : New.FinPlace E ↦ w.below F) ⁻¹' {v} := ⟨w₀, hw₀⟩
    have h_tsum : (∑' w : (fun w : New.FinPlace E ↦ w.below F) ⁻¹' {v},
        Complex.log (1 + -(1 * ((w : New.FinPlace E).q : ℂ) ^ (-(s : ℂ))))) =
        Complex.log (1 + -(1 * (w₀.q : ℂ) ^ (-(s : ℂ)))) := by
      rw [tsum_eq_single w1]
      intro ⟨w, hw⟩ hne
      exfalso; apply hne
      apply Subtype.ext
      rcases eq_or_eq_star_of_below_eq (hw.trans hw₀.symm) with rfl | rfl
      · rfl
      · exact h_split
    rw [h_tsum]
    by_cases hq_eq : w₀.q = v.q
    · have hε0 : ε v.asIdeal = 0 := by rw [← hw₀]; exact hε.apply_of_ramified w₀ h_split (hw₀.symm ▸ hq_eq)
      simp [hq_eq, hε0]
    · have hε_neg : ε v.asIdeal = -1 := by
        rw [← hw₀]; exact hε.apply_of_inert w₀ (natCast_one_notMem _) h_split (hw₀.symm ▸ hq_eq)
      have hq_sq : w₀.q = v.q ^ 2 := (finPlace_q_eq_or_sq w₀).resolve_left (by rwa [hw₀]) |> fun h ↦ by rwa [hw₀] at h
      have hx_eq : (1 + -(1 * (w₀.q : ℂ) ^ (-(s : ℂ)))) =
          (((1 - (v.q : ℝ) ^ (-s)) * (1 + (v.q : ℝ) ^ (-s)) : ℝ) : ℂ) := by
        rw [hq_sq, Nat.cast_pow, one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
          ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
        have h_pow2 : ((v.q : ℝ) ^ 2) ^ (-s) = ((v.q : ℝ) ^ (-s)) ^ 2 := by
          rw [← Real.rpow_natCast (v.q : ℝ) 2, ← Real.rpow_mul hq_pos.le,
            ← Real.rpow_natCast ((v.q : ℝ) ^ (-s)) 2, ← Real.rpow_mul hq_pos.le, mul_comm]
        rw [h_pow2]
        push_cast; ring
      have h1_eq : (1 + -(1 * (v.q : ℂ) ^ (-(s : ℂ)))) = ((1 - (v.q : ℝ) ^ (-s) : ℝ) : ℂ) := by
        rw [one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hq_pos.le]
        push_cast; ring
      have h2_eq : (1 + -(((ε v.asIdeal : ℤ) : ℂ) * (v.q : ℂ) ^ (-(s : ℂ)))) =
          ((1 + (v.q : ℝ) ^ (-s) : ℝ) : ℂ) := by
        rw [hε_neg, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg,
          ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hq_pos.le]
        push_cast; ring
      have hp1 : 0 < 1 - (v.q : ℝ) ^ (-s) := by linarith
      have hp2 : 0 < 1 + (v.q : ℝ) ^ (-s) := by linarith [Real.rpow_nonneg hq_pos.le (-s)]
      rw [hx_eq, h1_eq, h2_eq, ← Complex.ofReal_log (mul_pos hp1 hp2).le,
        ← Complex.ofReal_log hp1.le, ← Complex.ofReal_log hp2.le, Real.log_mul hp1.ne' hp2.ne',
        Complex.ofReal_add]

/-- Nonvanishing and elementary upper bound for `|Real.Gamma (-(k : ℝ) - 1 / 2)|⁻¹` via
`Real.Gamma_add_one` and `Real.Gamma_one_half_eq`. -/
private lemma abs_gamma_neg_half_inv_le (k : ℕ) :
    Real.Gamma (-(k : ℝ) - 1 / 2) ≠ 0 ∧ |Real.Gamma (-(k : ℝ) - 1 / 2)|⁻¹ ≤ ((k + 1).factorial : ℝ) := by
  induction k with
  | zero =>
    have h_eq : Real.Gamma (-(0 : ℕ) - 1 / 2) = -2 * Real.sqrt Real.pi := by
      have h1 := Real.Gamma_add_one (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
      rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by ring, Real.Gamma_one_half_eq] at h1
      simp only [Nat.cast_zero, neg_zero, zero_sub]
      linarith
    have hpi : 1 ≤ Real.sqrt Real.pi := by
      rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    refine ⟨by rw [h_eq]; positivity, ?_⟩
    rw [h_eq, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), abs_of_pos (Real.sqrt_pos.2 Real.pi_pos)]
    simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, neg_neg]
    rw [inv_le_one₀ (by positivity)]
    nlinarith
  | succ k ih =>
    have h_step := Real.Gamma_add_one (s := -((k + 1 : ℕ) : ℝ) - 1 / 2) (by push_cast; linarith)
    have h_arg : -((k + 1 : ℕ) : ℝ) - 1 / 2 + 1 = -(k : ℝ) - 1 / 2 := by push_cast; ring
    rw [h_arg] at h_step
    have hne : Real.Gamma (-((k + 1 : ℕ) : ℝ) - 1 / 2) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at h_step
      exact ih.1 h_step
    refine ⟨hne, ?_⟩
    have h_abs : |Real.Gamma (-(k : ℝ) - 1 / 2)| =
        ((k : ℝ) + 3 / 2) * |Real.Gamma (-((k + 1 : ℕ) : ℝ) - 1 / 2)| := by
      rw [h_step, abs_mul]
      congr 1
      have h_neg : -((k + 1 : ℕ) : ℝ) - 1 / 2 < 0 := by push_cast; linarith
      rw [abs_of_neg h_neg]; push_cast; ring
    have h_inv : |Real.Gamma (-((k + 1 : ℕ) : ℝ) - 1 / 2)|⁻¹ =
        ((k : ℝ) + 3 / 2) * |Real.Gamma (-(k : ℝ) - 1 / 2)|⁻¹ := by
      rw [h_abs, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [h_inv, Nat.factorial_succ, Nat.cast_mul]
    calc ((k : ℝ) + 3 / 2) * |Real.Gamma (-(k : ℝ) - 1 / 2)|⁻¹
        ≤ (((k + 2 : ℕ) : ℝ)) * ((k + 1).factorial : ℝ) := by
          refine mul_le_mul ?_ ih.2 (inv_nonneg.2 (abs_nonneg _)) (by positivity)
          push_cast; linarith
      _ = ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by push_cast; ring

/-- Nonvanishing and factorial upper bound for `Gammaℝ ((m + 1) : ℂ) / Gammaℝ (-m)` and
`Gammaℝ ((m + 3) : ℂ) / Gammaℝ (-m)` when `m` is odd (`m = 2 k + 1`). -/
private lemma gammaR_neg_odd_ratio_bound {m : ℕ} (hm : Odd m) (j : ℕ) (hj : j ≤ 1) :
    Complex.Gammaℝ (-(m : ℂ)) ≠ 0 ∧
      ‖Complex.Gammaℝ (((m + 1 + 2 * j : ℕ) : ℂ)) / Complex.Gammaℝ (-(m : ℂ))‖ ≤
        (((m + 1 + j).factorial : ℝ) ^ 2) := by
  obtain ⟨k, rfl⟩ := hm
  have h_arg_neg : (-(2 * k + 1 : ℕ) : ℂ) / 2 = ((-(k : ℝ) - 1 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have h_arg_pos : (((2 * k + 1 + 1 + 2 * j : ℕ) : ℂ)) / 2 = (((k + 1 + j : ℕ) : ℝ) : ℂ) := by
    push_cast; ring
  obtain ⟨hγ_ne, hγ_inv⟩ := abs_gamma_neg_half_inv_le k
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hGR_neg : Complex.Gammaℝ (-(2 * k + 1 : ℕ) : ℂ) =
      (Real.pi : ℂ) ^ (-(-(2 * k + 1 : ℕ) : ℂ) / 2) * (Real.Gamma (-(k : ℝ) - 1 / 2) : ℂ) := by
    rw [Complex.Gammaℝ_def, h_arg_neg, Complex.Gamma_ofReal]
  have hGR_neg_ne : Complex.Gammaℝ (-(2 * k + 1 : ℕ) : ℂ) ≠ 0 := by
    rw [hGR_neg]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl hpi_ne)) (Complex.ofReal_ne_zero.2 hγ_ne)
  refine ⟨hGR_neg_ne, ?_⟩
  have hGR_pos : Complex.Gammaℝ (((2 * k + 1 + 1 + 2 * j : ℕ) : ℂ)) =
      (Real.pi : ℂ) ^ (-(((2 * k + 1 + 1 + 2 * j : ℕ) : ℂ)) / 2) *
        ((k + j).factorial : ℝ) := by
    have h_add1 : ((k + 1 + j : ℕ) : ℝ) = ((k + j : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [Complex.Gammaℝ_def, h_arg_pos, Complex.Gamma_ofReal, h_add1, Real.Gamma_nat_eq_factorial]
  rw [hGR_pos, hGR_neg, norm_div, norm_mul, norm_mul]
  have h_pi1 : ‖(Real.pi : ℂ) ^ (-(((2 * k + 1 + 1 + 2 * j : ℕ) : ℂ)) / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
    simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1 + 1 + 2 * j)]
  have h_pi2 : 1 ≤ ‖(Real.pi : ℂ) ^ (-(-(2 * k + 1 : ℕ) : ℂ) / 2)‖ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    refine Real.one_le_rpow (by linarith [Real.pi_gt_three]) ?_
    simp only [Complex.div_ofNat_re, Complex.natCast_re, neg_neg]
    linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)]
  have h_fac1 : ((k + j).factorial : ℝ) ≤ ((2 * k + 1 + 1 + j).factorial : ℝ) :=
    mod_cast Nat.factorial_le (by omega)
  have h_fac2 : ((k + 1).factorial : ℝ) ≤ ((2 * k + 1 + 1 + j).factorial : ℝ) :=
    mod_cast Nat.factorial_le (by omega)
  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    div_eq_mul_inv, mul_inv]
  calc ‖(Real.pi : ℂ) ^ (-(((2 * k + 1 + 1 + 2 * j : ℕ) : ℂ)) / 2)‖ * ((k + j).factorial : ℝ) *
        (‖(Real.pi : ℂ) ^ (-(-(2 * k + 1 : ℕ) : ℂ) / 2)‖⁻¹ * |Real.Gamma (-(k : ℝ) - 1 / 2)|⁻¹)
      ≤ 1 * ((2 * k + 1 + 1 + j).factorial : ℝ) * (1 * ((2 * k + 1 + 1 + j).factorial : ℝ)) := by
        gcongr
        · exact inv_le_one_of_one_le₀ h_pi2
        · exact hγ_inv.trans h_fac2
    _ = ((2 * k + 1 + 1 + j).factorial : ℝ) ^ 2 := by ring

/-- The set `{s : ℂ | s ≠ 0 ∧ s ≠ 1 ∧ ∀ n : ℕ, (s + c) / 2 ≠ -(n : ℂ)}` (for `c : ℝ`) is open and
preconnected in `ℂ` (its complement lies on the real axis and misses `2`). -/
private lemma isOpen_and_isPreconnected_gammaDomain (c : ℝ) (hc : 0 ≤ c) :
    IsOpen {s : ℂ | s ≠ 0 ∧ s ≠ 1 ∧ ∀ n : ℕ, (s + (c : ℂ)) / 2 ≠ -(n : ℂ)} ∧
      IsPreconnected {s : ℂ | s ≠ 0 ∧ s ≠ 1 ∧ ∀ n : ℕ, (s + (c : ℂ)) / 2 ≠ -(n : ℂ)} := by
  let U : Set ℂ := {s : ℂ | s ≠ 0 ∧ s ≠ 1 ∧ ∀ n : ℕ, (s + (c : ℂ)) / 2 ≠ -(n : ℂ)}
  have h_eq : U = ({0, 1} ∪ Set.range (fun n : ℕ ↦ -2 * (n : ℂ) - (c : ℂ)))ᶜ := by
    ext s
    simp only [U, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_range, not_or, not_exists, and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun n ↦ ?_))
    constructor
    · intro h h'; apply h; linear_combination -h' / 2
    · intro h h'; apply h; linear_combination -2 * h'
  refine ⟨?_, ?_⟩
  · change IsOpen U
    rw [h_eq]
    refine (IsClosed.union (Set.Finite.isClosed (by simp)) ?_).isOpen_compl
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    let B : Finset ℕ := Finset.range (Nat.ceil (‖z + (c : ℂ)‖ / 2) + 2)
    have hB_ne : B.Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
    have h_ne (n : ℕ) : z ≠ -2 * (n : ℂ) - (c : ℂ) := fun h ↦ hz ⟨n, h.symm⟩
    let δ : ℝ := min 1 (B.inf' hB_ne fun n ↦ dist z (-2 * (n : ℂ) - (c : ℂ)))
    have hδ_pos : 0 < δ := by
      refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      exact fun n _ ↦ dist_pos.2 (h_ne n)
    refine ⟨δ, hδ_pos, fun w hw ⟨n, hn⟩ ↦ ?_⟩
    rw [Metric.mem_ball] at hw
    by_cases hnB : n ∈ B
    · have h1 : δ ≤ dist z (-2 * (n : ℂ) - (c : ℂ)) :=
        (min_le_right 1 _).trans (Finset.inf'_le (fun m : ℕ ↦ dist z (-2 * (m : ℂ) - (c : ℂ))) hnB)
      dsimp only at hn
      rw [← hn, dist_comm] at hw
      linarith
    · have hn_ge : Nat.ceil (‖z + (c : ℂ)‖ / 2) + 2 ≤ n := by
        simp only [B, Finset.mem_range, not_lt] at hnB; exact hnB
      have h_norm_w : ‖w + (c : ℂ)‖ = 2 * (n : ℝ) := by
        rw [← hn]
        have h_eq' : -2 * (n : ℂ) - (c : ℂ) + (c : ℂ) = -((2 * (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [h_eq', norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h_tri : ‖w + (c : ℂ)‖ ≤ ‖w - z‖ + ‖z + (c : ℂ)‖ := by
        have h_id : w + (c : ℂ) = (w - z) + (z + (c : ℂ)) := by ring
        rw [h_id]; exact norm_add_le _ _
      have h_wz : ‖w - z‖ < 1 := by
        rw [← dist_eq_norm]
        exact hw.trans_le (min_le_left _ _)
      have h_ceil : ‖z + (c : ℂ)‖ / 2 ≤ (Nat.ceil (‖z + (c : ℂ)‖ / 2) : ℝ) := Nat.le_ceil _
      have hn_r : (Nat.ceil (‖z + (c : ℂ)‖ / 2) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith
  · -- Elementary path-connectedness: every point with `z.im ≠ 0` lies in `U`, and `2 ∈ U`.
    have h_im_ne {z : ℂ} (hz : z.im ≠ 0) : z ∈ U := by
      refine ⟨fun h ↦ hz (by simp [h]), fun h ↦ hz (by simp [h]), fun n h ↦ hz ?_⟩
      have him := congrArg Complex.im h
      simp at him
      exact him
    have h_two : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num, fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.neg_re,
        Complex.natCast_re] at hre
      have h2 : (2 : ℂ).re = 2 := rfl
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have h_join_up (a : ℂ) (ha : a ∈ U) (him : 0 ≤ a.im) : JoinedIn U a (a + Complex.I) := by
      refine ⟨{ toFun := fun t ↦ a + ((t : ℝ) : ℂ) * Complex.I
                continuous_toFun := continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
                source' := by simp
                target' := by simp }, fun t ↦ ?_⟩
      change a + ((t : ℝ) : ℂ) * Complex.I ∈ U
      by_cases ht : (t : ℝ) = 0
      · simp only [ht, Complex.ofReal_zero, zero_mul, add_zero]; exact ha
      · refine h_im_ne ?_
        have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        linarith
    have h_join_hi (a b : ℂ) (ha : 0 < a.im) (hb : 0 < b.im) : JoinedIn U a b := by
      refine ⟨{ toFun := fun t ↦ (1 - (t : ℝ) : ℝ) • a + (t : ℝ) • b
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun t ↦ h_im_ne ?_⟩
      change ((1 - (t : ℝ) : ℝ) • a + (t : ℝ) • b).im ≠ 0
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      have h2 : 0 ≤ (t : ℝ) := t.2.1
      have h3 : (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im ≥ min a.im b.im := by
        have hmin1 : min a.im b.im ≤ a.im := min_le_left _ _
        have hmin2 : min a.im b.im ≤ b.im := min_le_right _ _
        nlinarith
      linarith [lt_min ha hb]
    have h_join_lo (a b : ℂ) (ha : a.im < 0) (hb : b.im < 0) : JoinedIn U a b := by
      refine ⟨{ toFun := fun t ↦ (1 - (t : ℝ) : ℝ) • a + (t : ℝ) • b
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun t ↦ h_im_ne ?_⟩
      change ((1 - (t : ℝ) : ℝ) • a + (t : ℝ) • b).im ≠ 0
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      have h2 : 0 ≤ (t : ℝ) := t.2.1
      have h3 : (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im ≤ max a.im b.im := by
        have hmax1 : a.im ≤ max a.im b.im := le_max_left _ _
        have hmax2 : b.im ≤ max a.im b.im := le_max_right _ _
        nlinarith
      linarith [max_lt ha hb]
    have h_two_lo : JoinedIn U ((2 : ℂ) - Complex.I) 2 := by
      refine ⟨{ toFun := fun t ↦ (2 : ℂ) - ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp }, fun t ↦ ?_⟩
      change (2 : ℂ) - ((1 - (t : ℝ) : ℝ) : ℂ) * Complex.I ∈ U
      by_cases ht : (t : ℝ) = 1
      · simp only [ht, sub_self, Complex.ofReal_zero, zero_mul, sub_zero]; exact h_two
      · refine h_im_ne ?_
        have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        have h2 : (2 : ℂ).im = 0 := rfl
        linarith
    have h_to_two (a : ℂ) (ha : a ∈ U) : JoinedIn U a (2 + Complex.I) := by
      by_cases him : 0 ≤ a.im
      · exact (h_join_up a ha him).trans (h_join_hi (a + Complex.I) (2 + Complex.I) (by simp; linarith) (by simp))
      · push Not at him
        exact (h_join_lo a (2 - Complex.I) him (by simp)).trans
          (h_two_lo.trans (h_join_up 2 h_two (by simp)))
    have h_pc : IsPathConnected U := ⟨2 + Complex.I, h_im_ne (by simp), fun a ha ↦ (h_to_two a ha).symm⟩
    exact h_pc.isConnected.isPreconnected

/-- **Unconditional nonvanishing and explicit bound for `L(-e, relChar ε e)` (`e ≠ 0`, zero
`Lib.Tate`, zero Gauss sums):** proved directly from `ζ_E = ζ_{E⁺} · L(s, ε)` and the self-dual
functional equation of the Dedekind zeta functions of `E` and `E⁺`. -/
theorem relChar_neg_natCast_ne_zero_and_norm_le {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] {ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hε : IsRelSymbol 1 E ε) {e : ℕ} (he : e ≠ 0) {Lc : ℂ}
    (hLc : New.IsDirichletValue (fun I ↦ ((relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) Lc) :
    Lc ≠ 0 ∧
      ‖Lc‖ ≤ ((discr E).natAbs : ℝ) ^ (e + 1) *
        (((e + 1).factorial : ℝ) ^ 2) ^ Module.finrank ℚ (maximalRealSubfield E) *
        Real.exp (2 * (Module.finrank ℚ E : ℝ)) := by
  classical
  let F := maximalRealSubfield E
  set d := Module.finrank ℚ F
  have hF_empty_cx : IsEmpty {w : InfinitePlace F // w.IsComplex} :=
    ⟨fun w ↦ (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal w.1)⟩
  have hF_cx : InfinitePlace.nrComplexPlaces F = 0 := Fintype.card_eq_zero
  have hF_real : InfinitePlace.nrRealPlaces F = d := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank F
    change InfinitePlace.nrRealPlaces F + 2 * InfinitePlace.nrComplexPlaces F = d at h
    omega
  have hE_empty_re : IsEmpty {w : InfinitePlace E // w.IsReal} :=
    ⟨fun w ↦ (InfinitePlace.not_isComplex_iff_isReal.2 w.2) (IsTotallyComplex.isComplex w.1)⟩
  have hE_real : InfinitePlace.nrRealPlaces E = 0 := Fintype.card_eq_zero
  have hE_cx : InfinitePlace.nrComplexPlaces E = d := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank E
    change InfinitePlace.nrRealPlaces E + 2 * InfinitePlace.nrComplexPlaces E = Module.finrank ℚ E at h
    have hdeg : Module.finrank ℚ E = 2 * d := by
      rw [← Module.finrank_mul_finrank ℚ F E, Algebra.IsQuadraticExtension.finrank_eq_two F E, mul_comm]
    omega
  have hDF_ge1 : (1 : ℝ) ≤ (discr F).natAbs := mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have hDE_ge1 : (1 : ℝ) ≤ (discr E).natAbs := mod_cast Int.natAbs_pos.2 (discr_ne_zero E)
  have hDF_pos : (0 : ℝ) < (discr F).natAbs := by linarith
  have hDE_pos : (0 : ℝ) < (discr E).natAbs := by linarith
  have hDF_le_DE : ((discr F).natAbs : ℝ) ≤ ((discr E).natAbs : ℝ) := by
    have h_nat : (discr F).natAbs ≤ (discr E).natAbs := by
      have h_eq := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) E (𝓞 E)
      have h_diff_pos : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 E)) := by
        rcases Nat.eq_zero_or_pos (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 E))) with h0 | hp
        · rw [h0, zero_mul] at h_eq
          exact absurd h_eq (Int.natAbs_ne_zero.2 (discr_ne_zero E))
        · exact hp
      have h_sq : (discr F).natAbs ≤ (discr F).natAbs ^ 2 := Nat.le_self_pow two_ne_zero _
      rw [h_eq, Algebra.IsQuadraticExtension.finrank_eq_two]
      exact h_sq.trans (Nat.le_mul_of_pos_left _ h_diff_pos)
    exact_mod_cast h_nat
  have hDF_abs : ((|(discr F : ℤ)| : ℤ) : ℂ) = (((discr F).natAbs : ℝ) : ℂ) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast, Complex.ofReal_natCast]
  have hDE_abs : ((|(discr E : ℤ)| : ℤ) : ℂ) = (((discr E).natAbs : ℝ) : ℂ) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast, Complex.ofReal_natCast]
  have h_ne0 : -(e : ℂ) ≠ 0 := neg_ne_zero.2 (Nat.cast_ne_zero.2 he)
  have h_ne1 : -(e : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) e]
  have h_e1_gt1 : (1 : ℝ) < ((e + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < e + 1 by omega)
  have h_e1_ge2 : 2 ≤ e + 1 := by omega
  have h_one_sub : (1 : ℂ) - -(e : ℂ) = ((e + 1 : ℕ) : ℂ) := by push_cast; ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  obtain ⟨f, hf_diff, hf_sum, hf_eq⟩ := hLc
  obtain ⟨ΛF, hΛF_diff, hΛF_fe, hΛF_right⟩ := exists_completedDedekindZeta_fe F
  obtain ⟨hζF_re, hζF_le⟩ := dedekindZeta_natCast_bounds F h_e1_ge2
  have hζF_ne : NumberField.dedekindZeta F ((e + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hζF_re; linarith
  have hζF_norm_ge1 : 1 ≤ ‖NumberField.dedekindZeta F ((e + 1 : ℕ) : ℂ)‖ :=
    hζF_re.trans (Complex.re_le_norm _)
  by_cases hev : Even e
  · -- Case 1: `Even e` (`e ≥ 2`, `relChar ε e = ε`, `m = e - 1` is odd).
    obtain ⟨ΛE, hΛE_diff, hΛE_fe, hΛE_right⟩ := exists_completedDedekindZeta_fe E
    obtain ⟨hζE_re, hζE_le⟩ := dedekindZeta_natCast_bounds E h_e1_ge2
    have hζE_ne : NumberField.dedekindZeta E ((e + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hζE_re; linarith
    let m : ℕ := e - 1
    have hm_odd : Odd m := by
      obtain ⟨r, hr⟩ := hev
      refine ⟨r - 1, ?_⟩
      omega
    have hm_eq : -(m : ℂ) = -(e : ℂ) + 1 := by
      have : m + 1 = e := by omega
      push_cast [← this]; ring
    let U : Set ℂ := {s : ℂ | s ≠ 0 ∧ s ≠ 1 ∧ ∀ n : ℕ, (s + ((1 : ℝ) : ℂ)) / 2 ≠ -(n : ℂ)}
    obtain ⟨hU_open, hU_conn⟩ := isOpen_and_isPreconnected_gammaDomain 1 (by norm_num)
    let rDE : ℝ := ((discr E).natAbs : ℝ) / ((discr F).natAbs : ℝ)
    have hrDE_pos : 0 < rDE := div_pos hDE_pos hDF_pos
    have hrDE_ne : (rDE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrDE_pos.ne'
    let RHS (s : ℂ) : ℂ := (rDE : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + 1) ^ d * f s * ΛF s
    have hRHS_diff : DifferentiableOn ℂ RHS U := by
      have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ (rDE : ℂ) ^ (s / 2)) U :=
        ((differentiable_id.div_const 2).const_cpow (Or.inl hrDE_ne)).differentiableOn
      have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.Gammaℝ (s + 1) ^ d) U := by
        refine (DifferentiableOn.pow ?_ d)
        intro s hs
        refine DifferentiableAt.differentiableWithinAt ?_
        rw [show (fun z : ℂ ↦ Complex.Gammaℝ (z + 1)) =
            fun z ↦ (Real.pi : ℂ) ^ (-(z + 1) / 2) * Complex.Gamma ((z + 1) / 2) from
          funext fun z ↦ Complex.Gammaℝ_def (z + 1)]
        exact ((((differentiableAt_id.add_const 1).neg).div_const 2).const_cpow (Or.inl hpi_ne)).mul
          ((Complex.differentiableAt_Gamma _ hs.2.2).comp s ((differentiableAt_id.add_const 1).div_const 2))
      have h3 : DifferentiableOn ℂ f U := hf_diff.mono fun s hs ↦ hs.2.1
      have h4 : DifferentiableOn ℂ ΛF U := hΛF_diff.mono fun s hs ↦ ⟨hs.1, hs.2.1⟩
      exact ((h1.mul h2).mul h3).mul h4
    have hΛE_U : DifferentiableOn ℂ ΛE U := hΛE_diff.mono fun s hs ↦ ⟨hs.1, hs.2.1⟩
    let εC : Ideal (𝓞 F) →* ℂ :=
      { toFun I := if I = ⊥ then 0 else ((ε I : ℤ) : ℂ)
        map_one' := by rw [ite_eq_right (show (1 : Ideal (𝓞 F)) ≠ ⊥ by simp), map_one, Int.cast_one]
        map_mul' I J := by
          by_cases hI : I = ⊥
          · simp [hI]
          · by_cases hJ : J = ⊥
            · simp [hJ]
            · simp [hI, hJ] }
    have hεC_norm (I : Ideal (𝓞 F)) : ‖εC I‖ ≤ 1 := by
      change ‖if I = ⊥ then 0 else ((ε I : ℤ) : ℂ)‖ ≤ 1
      by_cases hI : I = ⊥
      · simp [hI]
      · rw [ite_eq_right hI]
        have h_val : ∀ J : Ideal (𝓞 F), J ≠ ⊥ → ε J = 0 ∨ ε J = 1 ∨ ε J = -1 := fun J ↦ by
          induction J using UniqueFactorizationMonoid.induction_on_prime with
          | h₁ => intro h; exact absurd rfl h
          | h₂ K hK => intro _; obtain rfl : K = 1 := isUnit_iff_eq_one.1 hK; exact Or.inr (Or.inl (map_one ε))
          | h₃ K P hK hP ih =>
            intro _
            have h1 := hε.apply_prime_mem ⟨P, (Ideal.prime_iff_isPrime hP.ne_zero).1 hP, hP.ne_zero⟩
            rw [map_mul]
            rcases h1 with h | h | h <;> rcases ih hK with h' | h' | h' <;>
              simp [show ε P = _ from h, h']
        rcases h_val I hI with h | h | h <;> simp [h]
    have h_f_eq_euler (x : ℝ) (hx : 1 < x) :
        f (x : ℂ) = New.eulerProd (K := F) (fun v ↦ ((ε v.asIdeal : ℤ) : ℂ)) x := by
      have h1 := hf_sum (x : ℂ) (by simpa using hx)
      have h2 := New.hasSum_eulerProd (K := F) εC hεC_norm hx
      have h_eq_fn : (fun v : New.FinPlace F ↦ εC v.asIdeal) = fun v ↦ ((ε v.asIdeal : ℤ) : ℂ) := by
        funext v; simp [εC, v.ne_bot]
      rw [h_eq_fn] at h2
      refine (h1.congr_fun fun I ↦ ?_).unique h2
      by_cases hI : I = ⊥
      · subst hI
        have hx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (by linarith))
        simp [Ideal.absNorm_bot, Complex.zero_cpow hx0]
      · simp [relChar, hev, εC, hI]
    have h_eq_real (x : ℝ) (hx : 1 < x) : ΛE (x : ℂ) = RHS (x : ℂ) := by
      have hxC : 1 < (x : ℂ).re := by simpa using hx
      dsimp only [RHS]
      rw [hΛE_right (x : ℂ) hxC, hΛF_right (x : ℂ) hxC, h_f_eq_euler x hx,
        dedekindZeta_eq_mul_eulerProd_relSymbol hε hx, hE_real, hE_cx, hF_real, hF_cx,
        hDE_abs, hDF_abs]
      simp only [pow_zero, mul_one]
      have h_disc : (((discr E).natAbs : ℝ) : ℂ) ^ ((x : ℂ) / 2) =
          (rDE : ℂ) ^ ((x : ℂ) / 2) * (((discr F).natAbs : ℝ) : ℂ) ^ ((x : ℂ) / 2) := by
        rw [← Complex.mul_cpow_ofReal_nonneg hrDE_pos.le hDF_pos.le]
        congr 1
        dsimp only [rDE]
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hDF_pos.ne']
      rw [h_disc, ← gammaR_mul_gammaR_add_one (x : ℂ), mul_pow]
      ring
    -- By identity theorem (real half-line `(1, ∞)` accumulates at `2 ∈ U`), `ΛE = RHS` on all of `U`.
    have h_two_U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num, fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re,
        Complex.neg_re, Complex.natCast_re] at hre
      have h2 : (2 : ℂ).re = 2 := by norm_num
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have h_acc : (2 : ℂ) ∈ closure ({z : ℂ | ΛE z = RHS z} \ {(2 : ℂ)}) := by
      rw [Metric.mem_closure_iff]
      intro ε' hε'
      refine ⟨((2 + min (ε' / 2) (1 / 2) : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
      · exact h_eq_real _ (by linarith [lt_min (half_pos hε') (by norm_num : (0 : ℝ) < 1 / 2)])
      · intro h_eq
        have hre := congrArg Complex.re h_eq
        simp only [Complex.ofReal_re] at hre
        have h2 : (2 : ℂ).re = 2 := by norm_num
        linarith [lt_min (half_pos hε') (by norm_num : (0 : ℝ) < 1 / 2)]
      · rw [Complex.dist_eq, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [lt_min (half_pos hε') (by norm_num : (0 : ℝ) < 1 / 2)])]
        linarith [min_le_left (ε' / 2) (1 / 2)]
    have h_eqOn_U : Set.EqOn ΛE RHS U :=
      (hΛE_U.analyticOnNhd hU_open).eqOn_of_preconnected_of_mem_closure
        (hRHS_diff.analyticOnNhd hU_open) hU_conn h_two_U h_acc
    have h_neg_U : -(e : ℂ) ∈ U := ⟨h_ne0, h_ne1, fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.natCast_re,
        Complex.ofReal_re] at hre
      obtain ⟨r, hr⟩ := hev
      have h_int : (1 : ℤ) - (e : ℤ) = -2 * (n : ℤ) := by
        exact_mod_cast (by linarith : (1 : ℝ) - (e : ℝ) = -2 * (n : ℝ))
      omega⟩
    have h_at_neg := h_eqOn_U h_neg_U
    rw [hΛE_fe _ h_ne0 h_ne1, h_one_sub, hΛE_right _ (by simpa using h_e1_gt1),
      hE_real, hE_cx, hDE_abs] at h_at_neg
    dsimp only [RHS] at h_at_neg
    rw [hΛF_fe _ h_ne0 h_ne1, h_one_sub, hΛF_right _ (by simpa using h_e1_gt1),
      hF_real, hF_cx, hDF_abs, hf_eq] at h_at_neg
    simp only [pow_zero, mul_one] at h_at_neg
    have h_gR_pos_ne : Complex.Gammaℝ ((e + 1 : ℕ) : ℂ) ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl hpi_ne)) ?_
      exact Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
    have h_gR_pos2_ne : Complex.Gammaℝ (((e + 2 : ℕ) : ℂ)) ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl hpi_ne)) ?_
      exact Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
    obtain ⟨h_gR_neg_ne, h_gR_ratio⟩ := gammaR_neg_odd_ratio_bound hm_odd 1 le_rfl
    have hm_arg1 : -(m : ℂ) = -(e : ℂ) + 1 := hm_eq
    have hm_arg2 : ((m + 1 + 2 * 1 : ℕ) : ℂ) = ((e + 2 : ℕ) : ℂ) := by
      have : m + 1 + 2 * 1 = e + 2 := by omega
      exact_mod_cast this
    have hm_arg3 : m + 1 + 1 = e + 1 := by omega
    rw [hm_arg1] at h_gR_neg_ne h_gR_ratio
    rw [hm_arg2, hm_arg3] at h_gR_ratio
    have h_gc_eq : Complex.Gammaℂ ((e + 1 : ℕ) : ℂ) =
        Complex.Gammaℝ ((e + 1 : ℕ) : ℂ) * Complex.Gammaℝ ((e + 2 : ℕ) : ℂ) := by
      rw [← gammaR_mul_gammaR_add_one]
      congr 2; push_cast; ring
    have h_de_split : (((discr E).natAbs : ℝ) : ℂ) ^ (((e + 1 : ℕ) : ℂ) / 2) =
        (rDE : ℂ) ^ (((e + 1 : ℕ) : ℂ) / 2) * (((discr F).natAbs : ℝ) : ℂ) ^ (((e + 1 : ℕ) : ℂ) / 2) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hrDE_pos.le hDF_pos.le]
      congr 1; dsimp only [rDE]; rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hDF_pos.ne']
    rw [h_gc_eq, mul_pow, h_de_split] at h_at_neg
    have h_cancel_ne : (((discr F).natAbs : ℝ) : ℂ) ^ (((e + 1 : ℕ) : ℂ) / 2) *
        Complex.Gammaℝ ((e + 1 : ℕ) : ℂ) ^ d ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.ofReal_ne_zero.2 hDF_pos.ne')))
        (pow_ne_zero d h_gR_pos_ne)
    have h_eq_clean :
        (rDE : ℂ) ^ (((e + 1 : ℕ) : ℂ) / 2) * Complex.Gammaℝ ((e + 2 : ℕ) : ℂ) ^ d *
            NumberField.dedekindZeta E ((e + 1 : ℕ) : ℂ) =
          (rDE : ℂ) ^ (-(e : ℂ) / 2) * Complex.Gammaℝ (-(e : ℂ) + 1) ^ d * Lc *
            NumberField.dedekindZeta F ((e + 1 : ℕ) : ℂ) := by
      refine mul_left_cancel₀ h_cancel_ne ?_
      linear_combination h_at_neg
    have h_Lc_eq : Lc = (rDE : ℂ) ^ (((e + 1 : ℕ) : ℂ) / 2 - -(e : ℂ) / 2) *
        (Complex.Gammaℝ ((e + 2 : ℕ) : ℂ) / Complex.Gammaℝ (-(e : ℂ) + 1)) ^ d *
        (NumberField.dedekindZeta E ((e + 1 : ℕ) : ℂ) / NumberField.dedekindZeta F ((e + 1 : ℕ) : ℂ)) := by
      have h_pow_ne : (rDE : ℂ) ^ (-((e : ℂ) / 2)) ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hrDE_ne)
      have h_g_ne : Complex.Gammaℝ (-(e : ℂ) + 1) ^ d ≠ 0 := pow_ne_zero d h_gR_neg_ne
      rw [neg_div] at h_eq_clean ⊢
      rw [Complex.cpow_sub _ _ hrDE_ne, div_pow]
      field_simp [h_pow_ne, h_g_ne, hζF_ne]
      linear_combination -h_eq_clean
    refine ⟨?_, ?_⟩
    · rw [h_Lc_eq]
      exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl hrDE_ne))
        (pow_ne_zero d (div_ne_zero h_gR_pos2_ne h_gR_neg_ne))) (div_ne_zero hζE_ne hζF_ne)
    · rw [h_Lc_eq, norm_mul, norm_mul, norm_pow]
      have h_exp_r : ‖(rDE : ℂ) ^ (((e + 1 : ℕ) : ℂ) / 2 - -(e : ℂ) / 2)‖ ≤
          ((discr E).natAbs : ℝ) ^ (e + 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hrDE_pos]
        have h_re : (((e + 1 : ℕ) : ℂ) / 2 - -(e : ℂ) / 2).re = (e : ℝ) + 1 / 2 := by
          simp; ring
        rw [h_re]
        have hr_le : rDE ≤ ((discr E).natAbs : ℝ) := div_le_self hDE_pos.le hDF_ge1
        calc rDE ^ ((e : ℝ) + 1 / 2) ≤ ((discr E).natAbs : ℝ) ^ ((e : ℝ) + 1 / 2) :=
              Real.rpow_le_rpow hrDE_pos.le hr_le (by positivity)
          _ ≤ ((discr E).natAbs : ℝ) ^ (((e + 1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hDE_ge1 (by push_cast; linarith)
          _ = ((discr E).natAbs : ℝ) ^ (e + 1) := Real.rpow_natCast _ _
      have h_z_div : ‖NumberField.dedekindZeta E ((e + 1 : ℕ) : ℂ) /
          NumberField.dedekindZeta F ((e + 1 : ℕ) : ℂ)‖ ≤ Real.exp (2 * (Module.finrank ℚ E : ℝ)) := by
        rw [norm_div]
        exact (div_le_self (norm_nonneg _) hζF_norm_ge1).trans hζE_le
      gcongr
  · -- Case 2: `Odd e` (`e ≥ 1`, `relChar ε e = 1`, Dedekind zeta `ζ_F`).
    have hodd : Odd e := Nat.not_even_iff_odd.1 hev
    let U : Set ℂ := {s : ℂ | s ≠ 0 ∧ s ≠ 1 ∧ ∀ n : ℕ, (s + ((0 : ℝ) : ℂ)) / 2 ≠ -(n : ℂ)}
    obtain ⟨hU_open, hU_conn⟩ := isOpen_and_isPreconnected_gammaDomain 0 le_rfl
    let RHS (s : ℂ) : ℂ := (((discr F).natAbs : ℝ) : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ d * f s
    have hRHS_diff : DifferentiableOn ℂ RHS U := by
      have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ (((discr F).natAbs : ℝ) : ℂ) ^ (s / 2)) U :=
        ((differentiable_id.div_const 2).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.2 hDF_pos.ne'))).differentiableOn
      have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.Gammaℝ s ^ d) U := by
        refine DifferentiableOn.pow ?_ d
        intro s hs
        refine DifferentiableAt.differentiableWithinAt ?_
        change DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gammaℝ z) s
        rw [show (fun z : ℂ ↦ Complex.Gammaℝ z) = fun z ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from
          funext Complex.Gammaℝ_def]
        exact ((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hpi_ne)).mul
          ((Complex.differentiableAt_Gamma _ (by simpa using hs.2.2)).comp s
            (differentiableAt_id.div_const 2))
      exact (h1.mul h2).mul (hf_diff.mono fun s hs ↦ hs.2.1)
    have hΛF_U : DifferentiableOn ℂ ΛF U := hΛF_diff.mono fun s hs ↦ ⟨hs.1, hs.2.1⟩
    have h_eq_right (s : ℂ) (hs : 1 < s.re) : ΛF s = RHS s := by
      rw [hΛF_right s hs, hF_real, hF_cx, hDF_abs]
      simp only [pow_zero, mul_one, RHS]
      congr 1
      have h1 := DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower F hs
      have h2 := hf_sum s hs
      refine (h1.congr_fun fun I ↦ ?_).unique h2
      by_cases hI : I = ⊥
      · subst hI
        have hs0 : -s ≠ 0 := by
          intro h0; have := congrArg Complex.re (neg_eq_zero.1 h0); simp at this; linarith
        simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, Ideal.absNorm_bot,
          Complex.zero_cpow hs0]
      · simp [DedekindZetaZeroFree.Odlyzko.idealInverseNormPower, hI, relChar, hev]
    have h_two_U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num, fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_zero, add_zero, Complex.div_ofNat_re, Complex.neg_re,
        Complex.natCast_re] at hre
      have h2 : (2 : ℂ).re = 2 := by norm_num
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have h_ev : ΛF =ᶠ[nhds (2 : ℂ)] RHS := by
      filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
      exact h_eq_right s hs
    have h_eqOn_U : Set.EqOn ΛF RHS U :=
      (hΛF_U.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
        (hRHS_diff.analyticOnNhd hU_open) hU_conn h_two_U h_ev
    have h_neg_U : -(e : ℂ) ∈ U := ⟨h_ne0, h_ne1, fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_zero, add_zero, Complex.div_ofNat_re, Complex.neg_re,
        Complex.natCast_re] at hre
      obtain ⟨k, rfl⟩ := hodd
      have h_int : (2 * k + 1 : ℤ) = 2 * (n : ℤ) := by
        exact_mod_cast (by linarith : ((2 * k + 1 : ℕ) : ℝ) = 2 * (n : ℝ))
      omega⟩
    have h_at_neg := h_eqOn_U h_neg_U
    rw [hΛF_fe _ h_ne0 h_ne1, h_one_sub, hΛF_right _ (by simpa using h_e1_gt1),
      hF_real, hF_cx, hDF_abs] at h_at_neg
    dsimp only [RHS] at h_at_neg
    rw [hf_eq] at h_at_neg
    simp only [pow_zero, mul_one] at h_at_neg
    have h_gR_pos_ne : Complex.Gammaℝ ((e + 1 : ℕ) : ℂ) ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl hpi_ne)) ?_
      exact Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
    obtain ⟨h_gR_neg_ne, h_gR_ratio⟩ := gammaR_neg_odd_ratio_bound hodd 0 (Nat.zero_le 1)
    simp only [mul_zero, add_zero] at h_gR_ratio
    have hDF_ne : (((discr F).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hDF_pos.ne'
    have h_Lc_eq : Lc = (((discr F).natAbs : ℝ) : ℂ) ^ (((e + 1 : ℕ) : ℂ) / 2 - -(e : ℂ) / 2) *
        (Complex.Gammaℝ ((e + 1 : ℕ) : ℂ) / Complex.Gammaℝ (-(e : ℂ))) ^ d *
        NumberField.dedekindZeta F ((e + 1 : ℕ) : ℂ) := by
      have h_pow_ne : (((discr F).natAbs : ℝ) : ℂ) ^ (-((e : ℂ) / 2)) ≠ 0 :=
        Complex.cpow_ne_zero_iff.2 (Or.inl hDF_ne)
      have h_g_ne : Complex.Gammaℝ (-(e : ℂ)) ^ d ≠ 0 := pow_ne_zero d h_gR_neg_ne
      rw [neg_div] at h_at_neg ⊢
      rw [Complex.cpow_sub _ _ hDF_ne, div_pow]
      field_simp [h_pow_ne, h_g_ne]
      linear_combination -h_at_neg
    refine ⟨?_, ?_⟩
    · rw [h_Lc_eq]
      exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl hDF_ne))
        (pow_ne_zero d (div_ne_zero h_gR_pos_ne h_gR_neg_ne))) hζF_ne
    · rw [h_Lc_eq, norm_mul, norm_mul, norm_pow]
      have h_exp_r : ‖(((discr F).natAbs : ℝ) : ℂ) ^ (((e + 1 : ℕ) : ℂ) / 2 - -(e : ℂ) / 2)‖ ≤
          ((discr E).natAbs : ℝ) ^ (e + 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hDF_pos]
        have h_re : (((e + 1 : ℕ) : ℂ) / 2 - -(e : ℂ) / 2).re = (e : ℝ) + 1 / 2 := by
          simp; ring
        rw [h_re]
        calc ((discr F).natAbs : ℝ) ^ ((e : ℝ) + 1 / 2)
            ≤ ((discr E).natAbs : ℝ) ^ ((e : ℝ) + 1 / 2) :=
              Real.rpow_le_rpow hDF_pos.le hDF_le_DE (by positivity)
          _ ≤ ((discr E).natAbs : ℝ) ^ (((e + 1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hDE_ge1 (by push_cast; linarith)
          _ = ((discr E).natAbs : ℝ) ^ (e + 1) := Real.rpow_natCast _ _
      have h_exp_deg : Real.exp (2 * (Module.finrank ℚ F : ℝ)) ≤ Real.exp (2 * (Module.finrank ℚ E : ℝ)) := by
        refine Real.exp_le_exp.2 ?_
        have hd_le : Module.finrank ℚ F ≤ Module.finrank ℚ E :=
          Nat.le_of_dvd Module.finrank_pos ⟨_, (Module.finrank_mul_finrank ℚ F E).symm⟩
        have : (Module.finrank ℚ F : ℝ) ≤ (Module.finrank ℚ E : ℝ) := mod_cast hd_le
        linarith
      gcongr
      exact hζF_le.trans h_exp_deg

end NegativeIntegerLValues

end New.OddPart

/-! ## Smoothing primes of degree one suffice for the Deligne–Ribet congruence

`DeligneRibetStatement ℓ E b e n` quantifies over every smoothing prime `𝔮` of `E⁺` with `η 𝔮 ≠ 0`.
The elementary proof of the congruence (Shintani's cones, Cassou-Noguès' smoothing) reaches the
primes of degree one outside a finite set only. `DeligneRibetStatement.of_degreeOne` shows that
those are enough (`e ≠ 0`): two primes of degree one of the trivial class with different norms make
`val(p)^e · z₀ p` and `zₑ p` rational, and a prime `𝔭` of degree one in the class of `𝔮` with
`N𝔭 ≡ N𝔮` modulo a power of `ℓ` beyond their denominators (`New.chebotarev` over `E⁺`) transfers
the congruence from `𝔭` to `𝔮`. -/

namespace New.OddPart

section DegreeOneSmoothing

open Module
open scoped Pointwise

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

/-! ### Frobenius elements of `Gal(Ω/E⁺)` and the quadratic symbol of `E / E⁺` -/

/-- An element of `Gal(Ω/E⁺)` fixes `E` pointwise or acts on it as the complex conjugation. -/
lemma fix_or_star_of_galPlus (τ : Gal(New.Ω / maximalRealSubfield E)) :
    (∀ x : E, τ (algebraMap E New.Ω x) = algebraMap E New.Ω x) ∨
      ∀ x : E, τ (algebraMap E New.Ω x) = algebraMap E New.Ω (star x) := by
  classical
  have h_res (x : E) : τ (algebraMap E New.Ω x) = algebraMap E New.Ω (τ.restrictNormal E x) :=
    (τ.restrictNormal_commutes E x).symm
  have h_mem : τ.restrictNormal E ∈
      ({1, IsCMField.complexConj E} : Finset (E ≃ₐ[maximalRealSubfield E] E)) :=
    New.pair_complexConj_eq_univ (E := E) ▸ Finset.mem_univ _
  rw [Finset.mem_insert, Finset.mem_singleton] at h_mem
  rcases h_mem with h_one | h_conj
  · exact Or.inl fun x ↦ by rw [h_res, h_one, AlgEquiv.one_apply]
  · exact Or.inr fun x ↦ by rw [h_res, h_conj, New.complexConj_apply_eq_star]

/-- A prime `v` of `E⁺` with `η v ≠ 0` whose Frobenius fixes `E` is split in `E`: `η v = 1`. -/
lemma IsRelSymbol.apply_eq_one_of_isFrob_of_fix {ℓ : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    (v : FinPlace (maximalRealSubfield E)) (hv : η v.asIdeal ≠ 0)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v) {τ : Gal(New.Ω / maximalRealSubfield E)}
    (hτ : New.IsFrob A v.q τ)
    (h_fix : ∀ x : E, τ (algebraMap E New.Ω x) = algebraMap E New.Ω x) : η v.asIdeal = 1 := by
  have hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal := fun h ↦ hv (hη.apply_of_dvd v h)
  obtain ⟨w, hw, rfl⟩ := hA.exists_above (L := E)
  obtain ⟨g, hg⟩ : ∃ g : Gal(New.Ω / E), ∀ x : New.Ω, g x = (τ : New.Ω ≃+* New.Ω) x :=
    exists_gal_eq_of_fix (τ : New.Ω ≃+* New.Ω) h_fix
  have hg' (x : New.Ω) : g • x = τ • x := hg x
  have hg_frob : New.IsFrob A (w.below (maximalRealSubfield E)).q g := by
    refine ⟨New.mem_decompGroup_iff.2 fun x ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hg']; exact New.mem_decompGroup_iff.1 hτ.1 x
    · rw [hg']; exact hτ.2 x hx
  have hq : w.q = (w.below (maximalRealSubfield E)).q := by
    refine le_antisymm ?_ ?_
    · exact q_le_of_isFrob_gal hw (w.below (maximalRealSubfield E)).one_lt_q
        (fun x ↦ g.commutes x) hg_frob
    · obtain ⟨σ, hσ⟩ : ∃ σ : Gal(New.Ω / E), New.IsFrob A w.q σ := hw.exists_isFrob Gal(New.Ω / E)
      refine q_le_of_isFrob_gal hA w.one_lt_q (fun x ↦ ?_) hσ
      rw [IsScalarTower.algebraMap_apply (maximalRealSubfield E) E New.Ω]
      exact σ.commutes _
  exact hη.apply_of_split w hl fun h_star ↦ hv (hη.apply_of_ramified w h_star hq)

/-- A prime `v` of `E⁺` with `η v ≠ 0` whose Frobenius acts on `E` as the complex conjugation is
inert in `E`: `η v = -1`. -/
lemma IsRelSymbol.apply_eq_neg_one_of_isFrob_of_star {ℓ : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    (v : FinPlace (maximalRealSubfield E)) (hv : η v.asIdeal ≠ 0)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v) {τ : Gal(New.Ω / maximalRealSubfield E)}
    (hτ : New.IsFrob A v.q τ)
    (h_star : ∀ x : E, τ (algebraMap E New.Ω x) = algebraMap E New.Ω (star x)) :
    η v.asIdeal = -1 := by
  have hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal := fun h ↦ hv (hη.apply_of_dvd v h)
  obtain ⟨w, hw, rfl⟩ := hA.exists_above (L := E)
  have h_stab : τ • A = A := MulAction.mem_stabilizer_iff.1 hτ.1
  have hw_star : star w = w := by
    refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
    rw [New.mem_star_place, ← hw (star x), ← hw x]
    have h1 := New.smul_apply_smul_lt_one_iff (A := A) τ (x := algebraMap E New.Ω (x : E))
    rw [h_stab] at h1
    have h2 : τ • algebraMap E New.Ω (x : E) = algebraMap E New.Ω ((star x : 𝓞 E) : E) :=
      h_star x
    rw [h2] at h1
    exact h1
  exact hη.apply_of_inert w hl hw_star fun hq ↦ hv (hη.apply_of_ramified w hw_star hq)

omit [Algebra E New.Ω] in
/-- Outside the primes above `ℓ` and the primes below the ramified primes of `E`, `η` is not `0`. -/
lemma IsRelSymbol.finite_apply_eq_zero {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) :
    {v : FinPlace (maximalRealSubfield E) | η v.asIdeal = 0}.Finite := by
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  refine ((New.finite_natCast_mem (K := maximalRealSubfield E) ℓ).union
    ((finite_ramified_over_real (E := E)).image fun w ↦ w.below (maximalRealSubfield E))).subset
    fun v hv ↦ ?_
  by_cases hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal
  · exact Or.inl hl
  · obtain ⟨w, rfl⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield E) E) v
    have hv' : η (w.below (maximalRealSubfield E)).asIdeal = 0 := hv
    have h_star : star w = w := by
      by_contra h_split
      rw [hη.apply_of_split w hl h_split] at hv'
      exact one_ne_zero hv'
    refine Or.inr ⟨w, ⟨h_star, ?_⟩, rfl⟩
    by_contra h_q
    rw [hη.apply_of_inert w hl h_star h_q] at hv'
    norm_num at hv'

/-- **Chebotarev over `E⁺`, primes of degree one.** For `τ ∈ Gal(Ω/E⁺)`, a level `M` and a finite
set `S` of primes of `E⁺` there is a prime `v ∉ S` of prime norm with a Frobenius element `σ` that
agrees with `τ` on `E` and on the `ℓ ^ M`-th roots of unity. -/
theorem exists_degreeOne_isFrob (ℓ : ℕ) [New.ThePrime ℓ] (τ : Gal(New.Ω / maximalRealSubfield E))
    (M : ℕ) {S : Set (FinPlace (maximalRealSubfield E))} (hS : S.Finite) :
    ∃ v : FinPlace (maximalRealSubfield E), v ∉ S ∧ v.q.Prime ∧
      ∃ A : New.ClosurePlace, New.IsPlaceOver A v ∧
        ∃ σ : Gal(New.Ω / maximalRealSubfield E), New.IsFrob A v.q σ ∧
          (∀ x : E, σ (algebraMap E New.Ω x) = τ (algebraMap E New.Ω x)) ∧
          New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ M) σ =
            New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ M) τ := by
  have h_open : IsOpen ((fun σ : Gal(New.Ω / maximalRealSubfield E) ↦ τ⁻¹ * σ) ⁻¹'
      (New.Selmer.cyclotomicKerPlus ℓ E M : Set Gal(New.Ω / maximalRealSubfield E))) :=
    (New.Selmer.cyclotomicKerPlus ℓ E M).toOpenSubgroup.isOpen.preimage
      (continuous_const.mul continuous_id)
  have h_ne : ((fun σ : Gal(New.Ω / maximalRealSubfield E) ↦ τ⁻¹ * σ) ⁻¹'
      (New.Selmer.cyclotomicKerPlus ℓ E M : Set Gal(New.Ω / maximalRealSubfield E))).Nonempty :=
    ⟨τ, by
      change τ⁻¹ * τ ∈ New.Selmer.cyclotomicKerPlus ℓ E M
      rw [inv_mul_cancel]
      exact one_mem _⟩
  obtain ⟨v, hvS, hv_prime, A, hA, σ, hσW, hσ_frob, -⟩ := New.chebotarev h_open h_ne hS
  refine ⟨v, hvS, hv_prime, A, hA, σ, hσ_frob, ?_, ?_⟩
  · obtain ⟨⟨g, hg⟩, -⟩ : τ⁻¹ * σ ∈ (New.Selmer.toGalPlus E).range ⊓
        (New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ M)).ker := hσW
    intro x
    have hσ : σ = τ * New.Selmer.toGalPlus E g := by rw [hg, mul_inv_cancel_left]
    rw [hσ]
    change τ (g (algebraMap E New.Ω x)) = _
    rw [g.commutes]
  · obtain ⟨-, h_ker⟩ : τ⁻¹ * σ ∈ (New.Selmer.toGalPlus E).range ⊓
        (New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ M)).ker := hσW
    have h_one : New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ M)
        (τ⁻¹ * σ) = 1 := h_ker
    rw [map_mul, map_inv, inv_mul_eq_one] at h_one
    exact h_one.symm

/-! ### Primes of degree one in a prescribed class -/

/-- A prime of degree one of the trivial class (split in `E`, norm `≡ 1` modulo `ℓ ^ M`) outside a
finite set. -/
theorem IsRelSymbol.exists_degreeOne_prime_one {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) (M : ℕ)
    {S : Set (FinPlace (maximalRealSubfield E))} (hS : S.Finite) :
    ∃ v : FinPlace (maximalRealSubfield E), v ∉ S ∧ v.q.Prime ∧ η v.asIdeal = 1 ∧
      (v.q : ZMod (ℓ ^ M)) = 1 := by
  obtain ⟨v, hv, hv_prime, A, hA, σ, hσ, h_fix, h_cyc⟩ :=
    exists_degreeOne_isFrob (E := E) ℓ 1 M (hS.union hη.finite_apply_eq_zero)
  have hη0 : η v.asIdeal ≠ 0 := fun h ↦ hv (Or.inr h)
  have hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal := fun h ↦ hη0 (hη.apply_of_dvd v h)
  have hN : A ((ℓ ^ M : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA.valuation_natCast_eq_one_iff.2 hl, one_pow]
  refine ⟨v, fun h ↦ hv (Or.inl h), hv_prime,
    hη.apply_eq_one_of_isFrob_of_fix v hη0 hA hσ fun x ↦ (h_fix x).trans rfl, ?_⟩
  rw [← hσ.cyclotomicCharMod_eq hN, h_cyc, map_one, Units.val_one]

/-- **A prime of degree one in the class of a given prime.** For a prime `𝔮` of `E⁺` with
`η 𝔮 ≠ 0`, a level `M` and a finite set `S` there is a prime `v ∉ S` of prime norm with
`η v = η 𝔮` and `N v ≡ N 𝔮` modulo `ℓ ^ M`. -/
theorem IsRelSymbol.exists_degreeOne_prime_class {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    (𝔮 : FinPlace (maximalRealSubfield E)) (h𝔮 : η 𝔮.asIdeal ≠ 0) (M : ℕ)
    {S : Set (FinPlace (maximalRealSubfield E))} (hS : S.Finite) :
    ∃ v : FinPlace (maximalRealSubfield E), v ∉ S ∧ v.q.Prime ∧ η v.asIdeal = η 𝔮.asIdeal ∧
      (v.q : ZMod (ℓ ^ M)) = (𝔮.q : ZMod (ℓ ^ M)) := by
  have hl₀ : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal := fun h ↦ h𝔮 (hη.apply_of_dvd 𝔮 h)
  obtain ⟨w₀, rfl⟩ : ∃ w : FinPlace E, w.below (maximalRealSubfield E) = 𝔮 :=
    FinPlace.comap_surjective _ 𝔮
  have hA₀ : New.IsPlaceOver (New.placeOver w₀) (w₀.below (maximalRealSubfield E)) :=
    w₀.isPlaceOver_placeOver.isPlaceOver_below
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(New.Ω / maximalRealSubfield E),
      New.IsFrob (New.placeOver w₀) (w₀.below (maximalRealSubfield E)).q τ :=
    hA₀.exists_isFrob Gal(New.Ω / maximalRealSubfield E)
  have hN₀ : (New.placeOver w₀) ((ℓ ^ M : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA₀.valuation_natCast_eq_one_iff.2 hl₀, one_pow]
  obtain ⟨v, hv, hv_prime, A, hA, σ, hσ, h_fix, h_cyc⟩ :=
    exists_degreeOne_isFrob (E := E) ℓ τ M (hS.union hη.finite_apply_eq_zero)
  have hη0 : η v.asIdeal ≠ 0 := fun h ↦ hv (Or.inr h)
  have hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal := fun h ↦ hη0 (hη.apply_of_dvd v h)
  have hN : A ((ℓ ^ M : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA.valuation_natCast_eq_one_iff.2 hl, one_pow]
  refine ⟨v, fun h ↦ hv (Or.inl h), hv_prime, ?_, ?_⟩
  · rcases fix_or_star_of_galPlus τ with h | h
    · rw [hη.apply_eq_one_of_isFrob_of_fix v hη0 hA hσ fun x ↦ (h_fix x).trans (h x),
        hη.apply_eq_one_of_isFrob_of_fix _ h𝔮 hA₀ hτ h]
    · rw [hη.apply_eq_neg_one_of_isFrob_of_star v hη0 hA hσ fun x ↦ (h_fix x).trans (h x),
        hη.apply_eq_neg_one_of_isFrob_of_star _ h𝔮 hA₀ hτ h]
  · rw [← hσ.cyclotomicCharMod_eq hN, h_cyc, hτ.cyclotomicCharMod_eq hN₀]

/-! ### Two linear equations -/

/-- The determinant of the two equations given by two primes of the trivial class with different
norms: `(1 - N₁)(1 - N₂^(e+1)) - (1 - N₂)(1 - N₁^(e+1)) = (1 - N₁)(1 - N₂)(S(N₂) - S(N₁))` with
`S(N) = 1 + N + ⋯ + N^e`, which is not `0` for `e ≠ 0`. -/
lemma geomDet_ne_zero {N₁ N₂ e : ℕ} (h₁ : 1 < N₁) (h₂ : 1 < N₂) (h : N₁ ≠ N₂) (he : e ≠ 0) :
    (1 - (N₁ : ℤ)) * (1 - (N₂ : ℤ) ^ (e + 1)) - (1 - (N₂ : ℤ)) * (1 - (N₁ : ℤ) ^ (e + 1)) ≠ 0 := by
  have hS (N : ℤ) : 1 - N ^ (e + 1) = (1 - N) * ∑ i ∈ range (e + 1), N ^ i :=
    (mul_neg_geom_sum N (e + 1)).symm
  have h_mono : StrictMono fun N : ℕ ↦ ∑ i ∈ range (e + 1), N ^ i := fun a b hab ↦
    Finset.sum_lt_sum (fun i _ ↦ Nat.pow_le_pow_left hab.le i)
      ⟨1, Finset.mem_range.2 (by omega), by simpa using hab⟩
  have h_eq : (1 - (N₁ : ℤ)) * (1 - (N₂ : ℤ) ^ (e + 1)) - (1 - (N₂ : ℤ)) * (1 - (N₁ : ℤ) ^ (e + 1)) =
      (1 - (N₁ : ℤ)) * (1 - (N₂ : ℤ)) *
        (∑ i ∈ range (e + 1), (N₂ : ℤ) ^ i - ∑ i ∈ range (e + 1), (N₁ : ℤ) ^ i) := by
    rw [hS, hS]; ring
  rw [h_eq]
  refine mul_ne_zero (mul_ne_zero (by omega) (by omega)) (sub_ne_zero.2 fun h_sum ↦ ?_)
  have h_nat : ((∑ i ∈ range (e + 1), N₂ ^ i : ℕ) : ℤ) = ((∑ i ∈ range (e + 1), N₁ ^ i : ℕ) : ℤ) := by
    push_cast; exact h_sum
  exact h (h_mono.injective (Nat.cast_injective h_nat)).symm

/-- Two equations `(1 - Nᵢ) x - (1 - Nᵢ^(e+1)) y = rᵢ` with rational `rᵢ` and `N₁ ≠ N₂` force `x`
and `y` to be rational. -/
lemma exists_rat_of_two_equations {N₁ N₂ e : ℕ} (h₁ : 1 < N₁) (h₂ : 1 < N₂) (h : N₁ ≠ N₂)
    (he : e ≠ 0) {x y : ℂ} {r₁ r₂ : ℚ}
    (e₁ : (1 - (N₁ : ℂ)) * x - (1 - (N₁ : ℂ) ^ (e + 1)) * y = r₁)
    (e₂ : (1 - (N₂ : ℂ)) * x - (1 - (N₂ : ℂ) ^ (e + 1)) * y = r₂) :
    (∃ r : ℚ, x = r) ∧ ∃ r : ℚ, y = r := by
  have hδ := geomDet_ne_zero h₁ h₂ h he
  have hδC : (1 - (N₁ : ℂ)) * (1 - (N₂ : ℂ) ^ (e + 1)) -
      (1 - (N₂ : ℂ)) * (1 - (N₁ : ℂ) ^ (e + 1)) ≠ 0 := by exact_mod_cast hδ
  refine ⟨⟨(r₁ * (1 - (N₂ : ℚ) ^ (e + 1)) - r₂ * (1 - (N₁ : ℚ) ^ (e + 1))) /
      ((1 - (N₁ : ℚ)) * (1 - (N₂ : ℚ) ^ (e + 1)) - (1 - (N₂ : ℚ)) * (1 - (N₁ : ℚ) ^ (e + 1))), ?_⟩,
    ⟨(r₁ * (1 - (N₂ : ℚ)) - r₂ * (1 - (N₁ : ℚ))) /
      ((1 - (N₁ : ℚ)) * (1 - (N₂ : ℚ) ^ (e + 1)) - (1 - (N₂ : ℚ)) * (1 - (N₁ : ℚ) ^ (e + 1))), ?_⟩⟩
  · push_cast
    rw [eq_div_iff hδC]
    linear_combination (1 - (N₂ : ℂ) ^ (e + 1)) * e₁ - (1 - (N₁ : ℂ) ^ (e + 1)) * e₂
  · push_cast
    rw [eq_div_iff hδC]
    linear_combination (1 - (N₂ : ℂ)) * e₁ - (1 - (N₁ : ℂ)) * e₂

/-- A finite sum of rational complex numbers is rational. -/
lemma exists_rat_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℂ) (hf : ∀ i, ∃ r : ℚ, f i = r) :
    ∃ r : ℚ, ∑ i ∈ s, f i = r := by
  choose g hg using hf
  exact ⟨∑ i ∈ s, g i, by push_cast; exact Finset.sum_congr rfl fun i _ ↦ hg i⟩

/-! ### The congruence at one prime, and the reduction to primes of degree one -/

/-- The congruence of `DeligneRibetStatement` at one smoothing prime `𝔮` of `E⁺`. -/
def DeligneRibetAt (ℓ : ℕ) [New.ThePrime ℓ] (η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ)
    (b e n : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) : Prop :=
  ∀ q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ,
    (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
    (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
  ∀ z₀ zₑ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ,
    (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z₀ p)) →
    (∀ p, IsDirichletValue (classCoeff ℓ η b p) (-(e : ℂ)) (zₑ p)) →
  ∀ h : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ, ∃ (a : ℤ) (c : ℕ), ¬ℓ ∣ c ∧
    (c : ℂ) * (∑ p, (h p : ℂ) * (((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e *
        (z₀ p - (𝔮.q : ℂ) * z₀ (p * q₀⁻¹)) -
      ∑ p, (h p : ℂ) * (zₑ p - (𝔮.q : ℂ) ^ (e + 1) * zₑ (p * q₀⁻¹))) = (ℓ : ℂ) ^ n * a

omit [Algebra E New.Ω] in
/-- `DeligneRibetStatement` is `DeligneRibetAt` at every smoothing prime. -/
lemma deligneRibetStatement_iff {ℓ : ℕ} [New.ThePrime ℓ] {b e n : ℕ} :
    DeligneRibetStatement ℓ E b e n ↔ (n ≤ b → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ,
      IsRelSymbol ℓ E η → ∀ 𝔮 : FinPlace (maximalRealSubfield E), DeligneRibetAt ℓ η b e n 𝔮) :=
  Iff.rfl

/-- **The Deligne–Ribet congruence at the primes of degree one outside a finite set**: the
statement that the elementary proof (Shintani's cones, Cassou-Noguès' smoothing) reaches. The
finite set may depend on the symbol `η`. -/
def DeligneRibetStatementDegreeOne (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] (b e n : ℕ) : Prop :=
  n ≤ b → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
    ∃ S : Set (FinPlace (maximalRealSubfield E)), S.Finite ∧
      ∀ 𝔮 : FinPlace (maximalRealSubfield E), 𝔮 ∉ S → 𝔮.q.Prime → DeligneRibetAt ℓ η b e n 𝔮

omit [Algebra E New.Ω] in
/-- The congruence at every smoothing prime gives the degree-one form (with the empty set). -/
lemma DeligneRibetStatement.degreeOne {ℓ : ℕ} [New.ThePrime ℓ] {b e n : ℕ}
    (h : DeligneRibetStatement ℓ E b e n) : DeligneRibetStatementDegreeOne ℓ E b e n :=
  fun hn η hη ↦ ⟨∅, Set.finite_empty, fun 𝔮 _ _ ↦ h hn η hη 𝔮⟩

/-- **Rationality of the class values from the congruence at primes of degree one.** If the
congruence holds at the primes of degree one outside a finite set, then for every class `p` the
numbers `val(p)^e · z₀ p` and `zₑ p` are rational (`e ≠ 0`). -/
theorem DeligneRibetAt.exists_rat {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) {b e n : ℕ} (he : e ≠ 0)
    {S : Set (FinPlace (maximalRealSubfield E))} (hS : S.Finite)
    (H : ∀ 𝔮 : FinPlace (maximalRealSubfield E), 𝔮 ∉ S → 𝔮.q.Prime → DeligneRibetAt ℓ η b e n 𝔮)
    {z₀ zₑ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz₀ : ∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z₀ p))
    (hzₑ : ∀ p, IsDirichletValue (classCoeff ℓ η b p) (-(e : ℂ)) (zₑ p))
    (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) :
    (∃ r : ℚ, (((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e * z₀ p = r) ∧
      ∃ r : ℚ, zₑ p = r := by
  classical
  have step : ∀ v : FinPlace (maximalRealSubfield E), v ∉ S → v.q.Prime → η v.asIdeal = 1 →
      (v.q : ZMod (ℓ ^ b)) = 1 → ∃ r : ℚ,
        (1 - (v.q : ℂ)) * ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e * z₀ p) -
          (1 - (v.q : ℂ) ^ (e + 1)) * zₑ p = r := by
    intro v hvS hv_prime hvη hvc
    obtain ⟨a, c, hc, hac⟩ := H v hvS hv_prime 1 (by rw [hvc]; rfl) (by rw [hvη]; rfl) z₀ zₑ
      hz₀ hzₑ fun p' ↦ if p' = p then 1 else 0
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, inv_one, mul_one] at hac
    have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 ↦ hc (h0 ▸ dvd_zero ℓ)
    refine ⟨(ℓ : ℚ) ^ n * a / c, ?_⟩
    push_cast
    rw [eq_div_iff hc0]
    linear_combination hac
  obtain ⟨v₁, hv₁S, hv₁_prime, hv₁η, hv₁c⟩ := hη.exists_degreeOne_prime_one b hS
  have : NeZero v₁.q := ⟨hv₁_prime.ne_zero⟩
  obtain ⟨v₂, hv₂S, hv₂_prime, hv₂η, hv₂c⟩ := hη.exists_degreeOne_prime_one b
    (hS.union (New.finite_natCast_mem (K := maximalRealSubfield E) v₁.q))
  have h_ne : v₁.q ≠ v₂.q := fun h ↦ hv₂S (Or.inr (by
    rw [Set.mem_ofPred_eq, h]; exact Ideal.absNorm_mem v₂.asIdeal))
  obtain ⟨r₁, hr₁⟩ := step v₁ hv₁S hv₁_prime hv₁η hv₁c
  obtain ⟨r₂, hr₂⟩ := step v₂ (fun h ↦ hv₂S (Or.inl h)) hv₂_prime hv₂η hv₂c
  exact exists_rat_of_two_equations hv₁_prime.one_lt hv₂_prime.one_lt h_ne he hr₁ hr₂

/-- **Smoothing primes of degree one suffice.** For `e ≠ 0`, the Deligne–Ribet congruence at the
primes of degree one outside a finite set implies it at every smoothing prime. -/
theorem DeligneRibetStatement.of_degreeOne {ℓ : ℕ} [New.ThePrime ℓ] {b e n : ℕ} (he : e ≠ 0)
    (h : DeligneRibetStatementDegreeOne ℓ E b e n) : DeligneRibetStatement ℓ E b e n := by
  classical
  intro hn η hη 𝔮 q₀ hq₁ hq₂ z₀ zₑ hz₀ hzₑ w
  obtain ⟨S, hS, H⟩ := h hn η hη
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  have h𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero _
  have hrat := DeligneRibetAt.exists_rat hη he hS H hz₀ hzₑ
  -- `val(p)^e · z₀ p'` is rational for all classes `p`, `p'`
  have hrat₀ : ∀ p p' : (ZMod (ℓ ^ b))ˣ × ℤˣ, ∃ r : ℚ,
      ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e * z₀ p' = r) := by
    intro p p'
    rcases Nat.eq_zero_or_pos b with hb | hb
    · have h1 : ℓ ^ b = 1 := by rw [hb, pow_zero]
      have hlt := ZMod.val_lt ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b))
      have h0 : ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val = 0 := by omega
      exact ⟨0, by rw [h0, Nat.cast_zero, zero_pow he, zero_mul, Rat.cast_zero]⟩
    · obtain ⟨r, hr⟩ := (hrat p').1
      have : Fact (1 < ℓ ^ b) := ⟨Nat.one_lt_pow hb.ne' h_prime.one_lt⟩
      have hv : ((((p'.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 fun h0 ↦ Units.ne_zero p'.1 ((ZMod.val_eq_zero _).1 h0)
      refine ⟨(((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℚ) ^ e * r /
        (((p'.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℚ) ^ e, ?_⟩
      push_cast
      rw [← hr, eq_div_iff (pow_ne_zero e hv)]
      ring
  -- the two sums that carry the norm of the smoothing prime
  obtain ⟨rA, hA⟩ : ∃ r : ℚ, ∑ p, (w p : ℂ) *
      (((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e * z₀ (p * q₀⁻¹) = r :=
    exists_rat_sum_eq _ _ fun p ↦ by
      obtain ⟨r, hr⟩ := hrat₀ p (p * q₀⁻¹)
      exact ⟨w p * r, by push_cast; rw [← hr]; ring⟩
  obtain ⟨rB, hB⟩ : ∃ r : ℚ, ∑ p, (w p : ℂ) * zₑ (p * q₀⁻¹) = r :=
    exists_rat_sum_eq _ _ fun p ↦ by
      obtain ⟨r, hr⟩ := (hrat (p * q₀⁻¹)).2
      exact ⟨w p * r, by push_cast; rw [← hr]⟩
  have h_split (N : ℂ) :
      ∑ p, (w p : ℂ) * (((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e *
          (z₀ p - N * z₀ (p * q₀⁻¹)) - ∑ p, (w p : ℂ) * (zₑ p - N ^ (e + 1) * zₑ (p * q₀⁻¹)) =
        (∑ p, (w p : ℂ) * (((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e * z₀ p -
          ∑ p, (w p : ℂ) * zₑ p) - N * rA + N ^ (e + 1) * rB := by
    rw [← hA, ← hB]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  -- the `ℓ`-part of a common denominator of `rA`, `rB`
  have hd : rA.den * rB.den ≠ 0 := Nat.mul_ne_zero rA.den_nz rB.den_nz
  obtain ⟨t, d', hd', hdd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd ℓ h_prime.ne_one
  have hα : (d' : ℂ) * (ℓ : ℂ) ^ t * rA = ((rA.num * rB.den : ℤ) : ℂ) := by
    have h1 : ((rA.den * rB.den : ℕ) : ℚ) * rA = ((rA.num * rB.den : ℤ) : ℚ) := by
      push_cast; rw [← Rat.mul_den_eq_num rA]; ring
    have h2 : ((rA.den * rB.den : ℕ) : ℂ) * rA = ((rA.num * rB.den : ℤ) : ℂ) := by
      exact_mod_cast h1
    rw [← h2, hdd]; push_cast; ring
  have hβ : (d' : ℂ) * (ℓ : ℂ) ^ t * rB = ((rB.num * rA.den : ℤ) : ℂ) := by
    have h1 : ((rA.den * rB.den : ℕ) : ℚ) * rB = ((rB.num * rA.den : ℤ) : ℚ) := by
      push_cast; rw [← Rat.mul_den_eq_num rB]; ring
    have h2 : ((rA.den * rB.den : ℕ) : ℂ) * rB = ((rB.num * rA.den : ℤ) : ℂ) := by
      exact_mod_cast h1
    rw [← h2, hdd]; push_cast; ring
  -- a prime of degree one in the class of `𝔮`, congruent to it modulo `ℓ ^ max b (n + t)`
  obtain ⟨𝔭, h𝔭S, h𝔭_prime, h𝔭η, h𝔭c⟩ :=
    hη.exists_degreeOne_prime_class 𝔮 h𝔮 (max b (n + t)) hS
  have h_dvd : ((ℓ ^ max b (n + t) : ℕ) : ℤ) ∣ (𝔭.q : ℤ) - (𝔮.q : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by push_cast; exact h𝔭c.symm)
  have h𝔭b : (𝔮.q : ZMod (ℓ ^ b)) = (𝔭.q : ZMod (ℓ ^ b)) := by
    have h3 : ((𝔮.q : ℤ) : ZMod (ℓ ^ b)) = ((𝔭.q : ℤ) : ZMod (ℓ ^ b)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
        ((Int.natCast_dvd_natCast.2 (pow_dvd_pow ℓ (le_max_left b (n + t)))).trans h_dvd)
    exact_mod_cast h3
  obtain ⟨k, hk⟩ := h_dvd
  obtain ⟨T, hT⟩ : (𝔭.q : ℤ) - (𝔮.q : ℤ) ∣ (𝔭.q : ℤ) ^ (e + 1) - (𝔮.q : ℤ) ^ (e + 1) :=
    sub_dvd_pow_sub_pow _ _ _
  obtain ⟨j, hj⟩ : ∃ j, max b (n + t) = n + t + j := Nat.exists_eq_add_of_le (le_max_right b _)
  rw [hj] at hk
  obtain ⟨a, c, hc, hac⟩ := H 𝔭 h𝔭S h𝔭_prime q₀ (hq₁.trans h𝔭b) (hq₂.trans h𝔭η.symm) z₀ zₑ
    hz₀ hzₑ w
  have hkC : (𝔭.q : ℂ) - (𝔮.q : ℂ) = (ℓ : ℂ) ^ n * (ℓ : ℂ) ^ t * (ℓ : ℂ) ^ j * k := by
    have h4 : (((𝔭.q : ℤ) - (𝔮.q : ℤ) : ℤ) : ℂ) = (((ℓ ^ (n + t + j) : ℕ) : ℤ) * k : ℤ) := by
      rw [hk]
    push_cast at h4
    rw [h4]; ring
  have hTC : (𝔭.q : ℂ) ^ (e + 1) - (𝔮.q : ℂ) ^ (e + 1) = ((𝔭.q : ℂ) - (𝔮.q : ℂ)) * T := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hT
  refine ⟨d' * a + c * k * (ℓ : ℤ) ^ j * (rA.num * rB.den - T * (rB.num * rA.den)), c * d',
    fun h_dvd' ↦ ?_, ?_⟩
  · rcases h_prime.dvd_mul.1 h_dvd' with h5 | h5
    · exact hc h5
    · exact hd' h5
  · rw [h_split] at hac ⊢
    push_cast at hα hβ ⊢
    linear_combination (d' : ℂ) * hac - (c : ℂ) * d' * rB * hTC +
      (c : ℂ) * d' * ((rA : ℂ) - T * rB) * hkC +
      (c : ℂ) * k * (ℓ : ℂ) ^ n * (ℓ : ℂ) ^ j * (hα - (T : ℂ) * hβ)

/-- **One congruence per layer at primes of degree one.** For `e ≠ 0`, the congruence modulo
`ℓ ^ b` on the layer `b` at the primes of degree one outside a finite set implies
`DeligneRibetStatement ℓ E b e n` for every `n` (a multiple of `ℓ ^ b` is a multiple of `ℓ ^ n`
for `n ≤ b`, and the statement is empty for `n > b`). -/
theorem DeligneRibetStatement.of_degreeOne_diagonal {ℓ : ℕ} [New.ThePrime ℓ] {b e : ℕ} (he : e ≠ 0)
    (h : DeligneRibetStatementDegreeOne ℓ E b e b) (n : ℕ) : DeligneRibetStatement ℓ E b e n := by
  intro hn η hη 𝔮 q₀ hq₁ hq₂ z₀ zₑ hz₀ hzₑ w
  obtain ⟨a, c, hc, hac⟩ := DeligneRibetStatement.of_degreeOne he h le_rfl η hη 𝔮 q₀ hq₁ hq₂ z₀ zₑ
    hz₀ hzₑ w
  refine ⟨(ℓ : ℤ) ^ (b - n) * a, c, hc, ?_⟩
  rw [hac]
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn]

end DegreeOneSmoothing

/-! ### Smoothed class series and reduction of `DeligneRibetStatementDegreeOne` to Shintani ray-class congruences (Team E `erh-11`, `DeligneRibetSmoothed` & `DeligneRibetFromShintani`) -/

section SmoothedAndShintani

open CassouNogues

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

omit [IsCMField E] in
/-- Multiplying an ideal by a prime `𝔮` of class `q₀` moves it from the class `p * q₀⁻¹` to the
class `p`. -/
lemma classCoeff_mul_prime {ℓ : ℕ} {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} {b : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ)
    (J : Ideal (𝓞 (maximalRealSubfield E))) :
    classCoeff ℓ η b p (𝔮.asIdeal * J) = classCoeff ℓ η b (p * q₀⁻¹) J := by
  have hu : ((q₀.2 : ℤˣ) : ℤ) * ((q₀.2 : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have h_eta : η (𝔮.asIdeal * J) = ((p.2 : ℤˣ) : ℤ) ↔ η J = (((p * q₀⁻¹).2 : ℤˣ) : ℤ) := by
    rw [map_mul, ← hq₂, Prod.snd_mul, Prod.snd_inv, Units.val_mul, Int.units_inv_eq_self]
    constructor
    · intro h
      linear_combination ((q₀.2 : ℤˣ) : ℤ) * h - η J * hu
    · intro h
      linear_combination ((q₀.2 : ℤˣ) : ℤ) * h + ((p.2 : ℤˣ) : ℤ) * hu
  have h_norm : (Ideal.absNorm (𝔮.asIdeal * J) : ZMod (ℓ ^ b)) =
        ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) ↔
      (Ideal.absNorm J : ZMod (ℓ ^ b)) = (((p * q₀⁻¹).1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) := by
    have hq : (Ideal.absNorm 𝔮.asIdeal : ZMod (ℓ ^ b)) =
        ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) := hq₁.symm
    rw [map_mul, Nat.cast_mul, hq, Prod.fst_mul, Prod.fst_inv, Units.val_mul,
      mul_comm ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b))]
    exact (Units.eq_inv_mul_iff_mul_eq q₀.1).symm
  simp only [classCoeff, h_eta, h_norm]

open Classical in
/-- The coefficients of the smoothed class series: `classCoeff p I · (1 - N𝔮 · [𝔮 ∣ I])`. -/
noncomputable def smoothedClassCoeff (ℓ : ℕ) (η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ) (b : ℕ)
    (𝔮 : FinPlace (maximalRealSubfield E)) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ)
    (I : Ideal (𝓞 (maximalRealSubfield E))) : ℂ :=
  classCoeff ℓ η b p I * if 𝔮.asIdeal ∣ I then 1 - (𝔮.q : ℂ) else 1

omit [IsCMField E] in
/-- **The smoothed class series.** If `z p` is the value at `k` of the class series of `p`, for
every class `p`, then the value at `k` of the smoothed class series of `p` at a prime `𝔮` of class
`q₀` is `z p - N𝔮 · N𝔮^(-k) · z (p * q₀⁻¹)`. -/
theorem isDirichletValue_smoothedClassCoeff {ℓ : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} {b : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) {k : ℂ} {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, IsDirichletValue (classCoeff ℓ η b p) k (z p)) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) :
    IsDirichletValue (smoothedClassCoeff ℓ η b 𝔮 p) k
      (z p - (𝔮.q : ℂ) * ((𝔮.q : ℂ) ^ (-k) * z (p * q₀⁻¹))) := by
  classical
  have h1 : IsDirichletValue
      (fun I ↦ if 𝔮.asIdeal ∣ I then classCoeff ℓ η b p I else 0) k
      ((𝔮.q : ℂ) ^ (-k) * z (p * q₀⁻¹)) :=
    (hz (p * q₀⁻¹)).shift 𝔮.ne_bot fun J ↦ classCoeff_mul_prime hq₁ hq₂ p J
  have h2 := (hz p).add (h1.const_mul (-(𝔮.q : ℂ)))
  rw [neg_mul, ← sub_eq_add_neg] at h2
  refine h2.congr fun I _ ↦ ?_
  unfold smoothedClassCoeff
  split_ifs <;> ring

/-- **The Deligne–Ribet congruence at `𝔮` on the smoothed class series**: for the values `Z₀ p`,
`Zₑ p` at `0` and `-e` of the smoothed class series and every integer weight `h`,
`∑ h p · (val(p)^e · Z₀ p - Zₑ p) ∈ ℓ^n · ℤ_(ℓ)`. -/
def DeligneRibetSmoothedAt (ℓ : ℕ) [New.ThePrime ℓ] (η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ)
    (b e n : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) : Prop :=
  ∀ Z₀ Zₑ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ,
    (∀ p, IsDirichletValue (smoothedClassCoeff ℓ η b 𝔮 p) 0 (Z₀ p)) →
    (∀ p, IsDirichletValue (smoothedClassCoeff ℓ η b 𝔮 p) (-(e : ℂ)) (Zₑ p)) →
  ∀ h : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ, ∃ (a : ℤ) (c : ℕ), ¬ℓ ∣ c ∧
    (c : ℂ) * ∑ p, (h p : ℂ) *
      ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e * Z₀ p - Zₑ p) = (ℓ : ℂ) ^ n * a

omit [IsCMField E] in
/-- The congruence on the smoothed class series gives the congruence of `DeligneRibetStatement`
at `𝔮`. -/
theorem DeligneRibetAt.of_smoothed {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} {b e n : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)} (h : DeligneRibetSmoothedAt ℓ η b e n 𝔮) :
    DeligneRibetAt ℓ η b e n 𝔮 := by
  intro q₀ hq₁ hq₂ z₀ zₑ hz₀ hzₑ w
  obtain ⟨a, c, hc, hac⟩ := h _ _ (isDirichletValue_smoothedClassCoeff hq₁ hq₂ hz₀)
    (isDirichletValue_smoothedClassCoeff hq₁ hq₂ hzₑ) w
  refine ⟨a, c, hc, ?_⟩
  rw [← hac, ← Finset.sum_sub_distrib]
  simp only [neg_zero, Complex.cpow_zero, one_mul, neg_neg, Complex.cpow_natCast]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- The congruence of `DeligneRibetStatement` at `𝔮` gives the congruence on the smoothed class
series (the class series have values everywhere by `exists_isDirichletValue_classCoeff`). -/
theorem DeligneRibetAt.smoothed [Algebra E New.Ω] {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) {b e n : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)} (h𝔮 : η 𝔮.asIdeal ≠ 0)
    (h : DeligneRibetAt ℓ η b e n 𝔮) : DeligneRibetSmoothedAt ℓ η b e n 𝔮 := by
  intro Z₀ Zₑ hZ₀ hZₑ w
  obtain ⟨q₀, hq₁, hq₂⟩ := hη.exists_class_of_ne_zero b 𝔮.ne_bot h𝔮
  choose z₀ hz₀ using fun p ↦ exists_isDirichletValue_classCoeff hη b p 0
  choose zₑ hzₑ using fun p ↦ exists_isDirichletValue_classCoeff hη b p (-(e : ℂ))
  have he1 : -(e : ℂ) ≠ 1 := by
    intro h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at h2
    have h3 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    linarith
  have h₀ (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) := (hZ₀ p).unique zero_ne_one
    (isDirichletValue_smoothedClassCoeff hq₁ hq₂ hz₀ p)
  have hₑ (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) := (hZₑ p).unique he1
    (isDirichletValue_smoothedClassCoeff hq₁ hq₂ hzₑ p)
  obtain ⟨a, c, hc, hac⟩ := h q₀ hq₁ hq₂ z₀ zₑ hz₀ hzₑ w
  refine ⟨a, c, hc, ?_⟩
  rw [← hac, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [h₀ p, hₑ p]
  simp only [neg_zero, Complex.cpow_zero, one_mul, neg_neg, Complex.cpow_natCast]
  ring

/-- **The congruence at `𝔮` is the congruence on the smoothed class series.** -/
theorem deligneRibetAt_iff_smoothed [Algebra E New.Ω] {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) {b e n : ℕ}
    {𝔮 : FinPlace (maximalRealSubfield E)} (h𝔮 : η 𝔮.asIdeal ≠ 0) :
    DeligneRibetAt ℓ η b e n 𝔮 ↔ DeligneRibetSmoothedAt ℓ η b e n 𝔮 :=
  ⟨DeligneRibetAt.smoothed hη h𝔮, DeligneRibetAt.of_smoothed⟩

/-- For a prime `q`, a primitive `q`-th root of unity `ζ` and `a ∈ ℤ/q`, the sum of the values at
`a` of the nontrivial additive characters `x ↦ ζ ^ (j · x)`, `0 < j < q`, is `q - 1` for `a = 0` and
`-1` otherwise. -/
lemma sum_erase_zero_pow_mul_val {q : ℕ} (hq : q.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q)
    (a : ZMod q) :
    ∑ j ∈ (Finset.range q).erase 0, ζ ^ (j * a.val) = if a = 0 then (q : ℂ) - 1 else -1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have h0 : (0 : ℕ) ∈ Finset.range q := Finset.mem_range.2 hq.pos
  rw [Finset.sum_erase_eq_sub h0, zero_mul, pow_zero]
  split_ifs with ha
  · rw [ha, ZMod.val_zero]
    simp
  · have hval : a.val ≠ 0 := fun h ↦ ha ((ZMod.val_eq_zero a).1 h)
    have h_cop : Nat.Coprime a.val q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).2 fun h_dvd ↦
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hval) h_dvd) (not_le.2 (ZMod.val_lt a))).symm
    have hζ' : IsPrimitiveRoot (ζ ^ a.val) q := hζ.pow_of_coprime a.val h_cop
    have h_sum : ∑ j ∈ Finset.range q, ζ ^ (j * a.val) = 0 := by
      rw [← hζ'.geom_sum_eq_zero hq.one_lt]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
    rw [h_sum, zero_sub]

/-- A prime `𝔮` of prime norm `q` is the kernel of a ring homomorphism onto `ℤ/q`. -/
lemma exists_ringHom_zmod_ker_eq {F : Type*} [Field F] [NumberField F] (𝔮 : FinPlace F)
    (hq : 𝔮.q.Prime) : ∃ φ : 𝓞 F →+* ZMod 𝔮.q, RingHom.ker φ = 𝔮.asIdeal := by
  classical
  let _ : Fintype (𝓞 F ⧸ 𝔮.asIdeal) := Fintype.ofFinite _
  have h_card : Fintype.card (𝓞 F ⧸ 𝔮.asIdeal) = 𝔮.q := by
    rw [← Nat.card_eq_fintype_card, FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  let ψ : ZMod 𝔮.q ≃+* 𝓞 F ⧸ 𝔮.asIdeal := ZMod.ringEquivOfPrime _ hq h_card
  refine ⟨(ψ.symm : 𝓞 F ⧸ 𝔮.asIdeal →+* ZMod 𝔮.q).comp (Ideal.Quotient.mk 𝔮.asIdeal), ?_⟩
  ext x
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.coe_coe, map_eq_zero_iff _ ψ.symm.injective,
    Ideal.Quotient.eq_zero_iff_mem]

/-- **The smoothing factor as a sum of additive characters.** For `φ : 𝓞 →+* ℤ/q` with kernel `𝔮`
and a primitive `q`-th root of unity `ζ`, the factor `1 - N𝔮 · [x ∈ 𝔮]` is
`- ∑_{0 < j < q} ζ ^ (j · φ x)`. -/
lemma smoothingFactor_eq_neg_sum {F : Type*} [Field F] [NumberField F] {𝔮 : FinPlace F}
    (hq : 𝔮.q.Prime) {φ : 𝓞 F →+* ZMod 𝔮.q} (hφ : RingHom.ker φ = 𝔮.asIdeal) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 𝔮.q) (x : 𝓞 F) [Decidable (x ∈ 𝔮.asIdeal)] :
    (if x ∈ 𝔮.asIdeal then 1 - (𝔮.q : ℂ) else 1) =
      -∑ j ∈ (Finset.range 𝔮.q).erase 0, ζ ^ (j * (φ x).val) := by
  have hx : x ∈ 𝔮.asIdeal ↔ φ x = 0 := by rw [← hφ, RingHom.mem_ker]
  rw [sum_erase_zero_pow_mul_val hq hζ]
  by_cases h : x ∈ 𝔮.asIdeal
  · simp only [h, hx.1 h, ↓reduceIte]
    ring
  · simp only [h, mt hx.2 h, ↓reduceIte]
    ring

open Classical in
/-- **The Shintani–Cassou-Noguès congruence for ray-class functions** (Team E `erh-11`,
`DeligneRibetFromShintani`): `g₀`, `gₑ` are integer-valued functions on the ideals of `F`, supported
on the ideals prime to `𝔪`, invariant under multiplication by principal ideals `(α)` with `α`
totally positive and `α ≡ 1` modulo `𝔪`, with `g₀ I ≡ gₑ I · N(I)^e` modulo `ℓ ^ n`. Then for the
primes `𝔮` of prime norm outside a finite set, the value at `0` of the smoothed series of `g₀` and
the value at `-e` of the smoothed series of `gₑ` are congruent modulo `ℓ ^ n · ℤ_(ℓ)`. -/
def ShintaniCongruenceStatement (ℓ : ℕ) (F : Type) [Field F] [NumberField F] (e n : ℕ) : Prop :=
  ∀ 𝔪 : Ideal (𝓞 F), 𝔪 ≠ ⊥ → 𝔪 ≤ Ideal.span {(ℓ : 𝓞 F)} → ∀ g₀ gₑ : Ideal (𝓞 F) → ℤ,
    (∀ I : Ideal (𝓞 F), I ⊔ 𝔪 ≠ ⊤ → g₀ I = 0) → (∀ I : Ideal (𝓞 F), I ⊔ 𝔪 ≠ ⊤ → gₑ I = 0) →
    (∀ α : 𝓞 F, α - 1 ∈ 𝔪 → (∀ φ : F →+* ℝ, 0 < φ (α : F)) →
      ∀ I : Ideal (𝓞 F), g₀ (Ideal.span {α} * I) = g₀ I) →
    (∀ α : 𝓞 F, α - 1 ∈ 𝔪 → (∀ φ : F →+* ℝ, 0 < φ (α : F)) →
      ∀ I : Ideal (𝓞 F), gₑ (Ideal.span {α} * I) = gₑ I) →
    (∀ I : Ideal (𝓞 F), (ℓ : ℤ) ^ n ∣ g₀ I - gₑ I * (Ideal.absNorm I : ℤ) ^ e) →
    ∃ S : Set (FinPlace F), S.Finite ∧ ∀ 𝔮 : FinPlace F, 𝔮 ∉ S → 𝔮.q.Prime → ∀ z₀ zₑ : ℂ,
      IsDirichletValue (fun I ↦ (g₀ I : ℂ) * if 𝔮.asIdeal ∣ I then 1 - (𝔮.q : ℂ) else 1) 0 z₀ →
      IsDirichletValue (fun I ↦ (gₑ I : ℂ) * if 𝔮.asIdeal ∣ I then 1 - (𝔮.q : ℂ) else 1)
        (-(e : ℂ)) zₑ →
      InPowLocal ℓ n (z₀ - zₑ)

open Classical in
/-- The indicator of the class `p`, with integer values. -/
noncomputable def classInd (ℓ : ℕ) (η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ) (b : ℕ)
    (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) (I : Ideal (𝓞 (maximalRealSubfield E))) : ℤ :=
  if η I = ((p.2 : ℤˣ) : ℤ) ∧
      (Ideal.absNorm I : ZMod (ℓ ^ b)) = ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) then 1 else 0

omit [IsCMField E] in
lemma classCoeff_eq_classInd (ℓ : ℕ) (η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ) (b : ℕ)
    (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) (I : Ideal (𝓞 (maximalRealSubfield E))) :
    classCoeff ℓ η b p I = (classInd ℓ η b p I : ℂ) := by
  classical
  unfold classCoeff classInd
  split_ifs <;> simp

/-- `η` and the full quadratic symbol `ε` agree on the ideals with no prime factor above `ℓ`. -/
lemma IsRelSymbol.apply_eq_of_forall_notMem {ℓ : ℕ}
    {η ε : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    (hε : IsRelSymbol 1 E ε) (I : Ideal (𝓞 (maximalRealSubfield E))) (hI : I ≠ ⊥)
    (h_no : ∀ v : FinPlace (maximalRealSubfield E),
      (ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal → ¬v.asIdeal ∣ I) : η I = ε I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ J hJ => obtain rfl : J = 1 := isUnit_iff_eq_one.1 hJ; rw [map_one, map_one]
  | h₃ J P hJ hP ih =>
    let v : FinPlace (maximalRealSubfield E) :=
      ⟨P, (Ideal.prime_iff_isPrime hP.ne_zero).1 hP, hP.ne_zero⟩
    have hv_l : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal := fun h ↦
      h_no v h (dvd_mul_right P J)
    rw [map_mul, map_mul, hη.apply_eq_of_notMem hε v hv_l,
      ih hJ (fun u hu hd ↦ h_no u hu (hd.mul_left P))]

/-- **The modulus of the classes.** There is a nonzero ideal `𝔪 ⊆ (ℓ)` of `𝓞 E⁺` such that `η`
vanishes on the ideals not prime to `𝔪`, and such that `η (α) = 1` and `N(α) ≡ 1` modulo `ℓ ^ b`
for every totally positive `α ≡ 1` modulo `𝔪`. -/
theorem IsRelSymbol.exists_class_modulus [Algebra E New.Ω] {ℓ : ℕ} [New.ThePrime ℓ]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η) (b : ℕ) :
    ∃ 𝔪 : Ideal (𝓞 (maximalRealSubfield E)), 𝔪 ≠ ⊥ ∧
      𝔪 ≤ Ideal.span {(ℓ : 𝓞 (maximalRealSubfield E))} ∧
      (∀ I : Ideal (𝓞 (maximalRealSubfield E)), I ⊔ 𝔪 ≠ ⊤ → η I = 0) ∧
      ∀ α : 𝓞 (maximalRealSubfield E), α - 1 ∈ 𝔪 →
        (∀ φ : maximalRealSubfield E →+* ℝ, 0 < φ (α : maximalRealSubfield E)) →
        η (Ideal.span {α}) = 1 ∧ ((Ideal.span {α}).absNorm : ZMod (ℓ ^ b)) = 1 := by
  classical
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b h_prime.ne_zero⟩
  obtain ⟨ε, hε⟩ := exists_isRelSymbol E 1
  obtain ⟨m_ε, hm_ε, hm_ε_zero, hm_ε_span⟩ := exists_relSymbol_modulus hε
  set q : ℕ := ℓ ^ max b 1 with hq_def
  have hq_ne : q ≠ 0 := pow_ne_zero _ h_prime.ne_zero
  let m_q : Ideal (𝓞 (maximalRealSubfield E)) := Ideal.span {(q : 𝓞 (maximalRealSubfield E))}
  have hm_q : m_q ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 hq_ne)
  have hq_mem (P : Ideal (𝓞 (maximalRealSubfield E))) (hP : P.IsPrime)
      (h : (q : 𝓞 (maximalRealSubfield E)) ∈ P) : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ P := by
    rw [hq_def, Nat.cast_pow] at h
    exact hP.mem_of_pow_mem _ h
  refine ⟨m_q * m_ε, mul_ne_zero hm_q hm_ε, ?_, ?_, ?_⟩
  · refine Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    refine Ideal.mem_span_singleton.2 ⟨((ℓ ^ (max b 1 - 1) : ℕ) : 𝓞 (maximalRealSubfield E)), ?_⟩
    rw [hq_def, ← Nat.cast_mul, ← pow_succ', Nat.sub_add_cancel (le_max_right b 1)]
  · intro I hI
    obtain ⟨P, hP_max, hP_le⟩ := Ideal.exists_le_maximal _ hI
    have hP_prime : P.IsPrime := hP_max.isPrime
    have hm_le : m_q * m_ε ≤ P := le_sup_right.trans hP_le
    have hP_ne : P ≠ ⊥ := fun h ↦ mul_ne_zero hm_q hm_ε (le_bot_iff.1 (h ▸ hm_le))
    let v : FinPlace (maximalRealSubfield E) := ⟨P, hP_prime, hP_ne⟩
    obtain ⟨J, rfl⟩ : P ∣ I := Ideal.dvd_iff_le.2 (le_sup_left.trans hP_le)
    have hηP : η P = 0 := by
      by_cases hl : (ℓ : 𝓞 (maximalRealSubfield E)) ∈ P
      · exact hη.apply_of_dvd v hl
      · rcases hP_prime.mul_le.1 hm_le with h1 | h1
        · exact absurd (hq_mem P hP_prime (h1 (Ideal.mem_span_singleton_self _))) hl
        · have h2 : η v.asIdeal = ε v.asIdeal := hη.apply_eq_of_notMem hε v hl
          have h3 : ε P = 0 := (hm_ε_zero P hP_ne).2 (by
            rw [sup_eq_left.2 h1]; exact hP_prime.ne_top)
          exact h2.trans h3
    rw [map_mul, hηP, zero_mul]
  · intro α hmem hpos
    have h_mε : α - 1 ∈ m_ε := Ideal.mul_le_right hmem
    have h_mq : α - 1 ∈ m_q := Ideal.mul_le_left hmem
    have h_norm_pos : 0 < Algebra.norm ℤ α := norm_int_pos_of_totallyReal_pos hpos
    have hα : α ≠ 0 := fun h ↦ by rw [h, Algebra.norm_zero] at h_norm_pos; exact lt_irrefl _ h_norm_pos
    have hsp_ne : Ideal.span {α} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hα
    have h_mlb : α - 1 ∈ Ideal.span {((ℓ ^ b : ℕ) : 𝓞 (maximalRealSubfield E))} := by
      obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.1 h_mq
      obtain ⟨r, hr⟩ : ℓ ^ b ∣ q := pow_dvd_pow ℓ (le_max_left b 1)
      refine Ideal.mem_span_singleton.2 ⟨(r : 𝓞 (maximalRealSubfield E)) * β, ?_⟩
      rw [hβ, hr, Nat.cast_mul]; ring
    refine ⟨?_, ?_⟩
    · have h_no : ∀ v : FinPlace (maximalRealSubfield E),
          (ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal → ¬v.asIdeal ∣ Ideal.span {α} := by
        intro v hvl hdvd
        have hαv : α ∈ v.asIdeal := (Ideal.dvd_iff_le.1 hdvd) (Ideal.mem_span_singleton_self α)
        have hqv : (q : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal := by
          rw [hq_def, Nat.cast_pow]; exact Ideal.pow_mem_of_mem _ hvl _ (le_max_right b 1)
        have hsubv : α - 1 ∈ v.asIdeal := ((Ideal.span_singleton_le_iff_mem _).2 hqv) h_mq
        have h1 : (1 : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal := by
          simpa using v.asIdeal.sub_mem hαv hsubv
        exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
      rw [hη.apply_eq_of_forall_notMem hε _ hsp_ne h_no, hm_ε_span α hα h_mε hpos]
    · have h_norm_mod : ((Algebra.norm ℤ α : ℤ) : ZMod (ℓ ^ b)) = 1 :=
        norm_int_cast_zmod_eq_one_of_sub_mem h_mlb
      rw [Ideal.absNorm_span_singleton]
      have h1 : (((Algebra.norm ℤ α).natAbs : ℤ) : ZMod (ℓ ^ b)) = 1 := by
        rw [Int.natAbs_of_nonneg h_norm_pos.le]; exact h_norm_mod
      simpa using h1

/-- **The dictionary (Team E `erh-11`, `DeligneRibetFromShintani`).** The Shintani–Cassou-Noguès
congruence for ray-class functions on `E⁺` gives `DeligneRibetStatementDegreeOne ℓ E b e n`. -/
theorem DeligneRibetStatementDegreeOne.of_shintani [Algebra E New.Ω] {ℓ : ℕ} [New.ThePrime ℓ]
    {b e n : ℕ} (h : ShintaniCongruenceStatement ℓ (maximalRealSubfield E) e n) :
    DeligneRibetStatementDegreeOne ℓ E b e n := by
  classical
  intro hn η hη
  have h_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨h_prime.ne_zero⟩
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b h_prime.ne_zero⟩
  obtain ⟨𝔪, h𝔪, h𝔪ℓ, h_supp, h_inv⟩ := hη.exists_class_modulus b
  have hW (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) := h 𝔪 h𝔪 h𝔪ℓ
    (fun I ↦ ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) ^ e * classInd ℓ η b p I)
    (classInd ℓ η b p)
    (fun I hI ↦ by
      have h0 : classInd ℓ η b p I = 0 := by
        unfold classInd
        rw [ite_eq_right fun hc ↦ Units.ne_zero p.2 (hc.1.symm.trans (h_supp I hI))]
      rw [h0, mul_zero])
    (fun I hI ↦ by
      unfold classInd
      rw [ite_eq_right fun hc ↦ Units.ne_zero p.2 (hc.1.symm.trans (h_supp I hI))])
    (fun α hα hpos I ↦ by
      obtain ⟨h1, h2⟩ := h_inv α hα hpos
      simp only [classInd, map_mul, h1, one_mul, Nat.cast_mul, h2])
    (fun α hα hpos I ↦ by
      obtain ⟨h1, h2⟩ := h_inv α hα hpos
      simp only [classInd, map_mul, h1, one_mul, Nat.cast_mul, h2])
    (fun I ↦ by
      unfold classInd
      split_ifs with hc
      · rw [mul_one, one_mul]
        have h3 : (((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) : ZMod (ℓ ^ b)) =
            ((Ideal.absNorm I : ℤ) : ZMod (ℓ ^ b)) := by
          push_cast
          rw [ZMod.natCast_zmod_val, hc.2]
        have h4 : ((ℓ ^ b : ℕ) : ℤ) ∣ ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℕ) : ℤ) -
            (Ideal.absNorm I : ℤ) := by
          have h5 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3.symm
          exact h5
        have h6 : ((ℓ : ℤ) ^ n) ∣ ((ℓ ^ b : ℕ) : ℤ) := by
          rw [Nat.cast_pow]; exact pow_dvd_pow _ hn
        exact (h6.trans h4).trans (sub_dvd_pow_sub_pow _ _ e)
      · simp)
  choose S hS hSW using hW
  refine ⟨⋃ p, S p, Set.finite_iUnion hS, fun 𝔮 h𝔮 h𝔮_prime ↦ DeligneRibetAt.of_smoothed ?_⟩
  intro Z₀ Zₑ hZ₀ hZₑ w
  have h_each (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) : InPowLocal ℓ n
      ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e * Z₀ p - Zₑ p) := by
    refine hSW p 𝔮 (fun hmem ↦ h𝔮 (Set.mem_iUnion.2 ⟨p, hmem⟩)) h𝔮_prime _ _ ?_ ?_
    · refine ((hZ₀ p).const_mul
        ((((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)).val : ℂ) ^ e)).congr fun I _ ↦ ?_
      unfold smoothedClassCoeff
      rw [classCoeff_eq_classInd]
      push_cast
      ring
    · refine (hZₑ p).congr fun I _ ↦ ?_
      unfold smoothedClassCoeff
      rw [classCoeff_eq_classInd]
  exact InPowLocal.sum h_prime Finset.univ fun p _ ↦ (h_each p).int_mul (w p)

end SmoothedAndShintani

end New.OddPart

/-! ## Final M2 Assembly: Named Cited Inputs (`PR #1412`, Roadmap §10.11) and `ERH.target2_oddClasses_of_brumerStark_deligneRibet` -/

/-- **Layer-hypothesis check (`GoldbachResearch` PR `#1412`, `dyadic-deligne-ribet-audit.md` §1):**
for every totally real number field `k`, every `P : New.Parameters k`, and every tower exponent `s`,
the maximal totally real subfield `E⁺ = maximalRealSubfield (P.E s)` has `[E⁺ : ℚ] ≥ 3840 > 1`
(since `18480 ∣ P.q₀` and `φ(18480) = 3840`). In particular `E⁺ ≠ ℚ` holds unconditionally on every
cyclotomic layer, discharging the `K ≠ ℚ` setup hypothesis of Deligne–Ribet (1980, Theorem (0.4)). -/
theorem New.OddPart.one_lt_finrank_maximalRealSubfield_E
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) :
    1 < Module.finrank ℚ (maximalRealSubfield (P.E s)) := by
  have hdeg : Module.finrank ℚ (P.E s) = 2 * Module.finrank ℚ (maximalRealSubfield (P.E s)) := by
    rw [← Module.finrank_mul_finrank ℚ (maximalRealSubfield (P.E s)) (P.E s),
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield (P.E s)) (P.E s), mul_comm]
  have hfr : Module.finrank ℚ (P.E s) = 2 * New.Core.numInfPlaces (P.E s) :=
    New.finrank_eq_two_mul_card_infinitePlace (P.E s)
  have hinf := P.numInfPlaces_E s
  have h_eq : Module.finrank ℚ (maximalRealSubfield (P.E s)) =
      Module.finrank (New.abelianSubfield k) k * (New.towerDeg s * P.q₀.totient) := by
    omega
  have h_tot_dvd : (3 : ℕ).totient ∣ P.q₀.totient := Nat.totient_dvd_of_dvd P.three_dvd_q₀
  have h_tot_pos : 0 < P.q₀.totient := Nat.totient_pos.2 (NeZero.pos P.q₀)
  have h_tot_ge : 2 ≤ P.q₀.totient := by
    have h1 : (3 : ℕ).totient ≤ P.q₀.totient := Nat.le_of_dvd h_tot_pos h_tot_dvd
    have h2 : (3 : ℕ).totient = 2 := Nat.totient_prime Nat.prime_three
    omega
  have h_ab_pos : 1 ≤ Module.finrank (New.abelianSubfield k) k := Module.finrank_pos
  have h_td_pos : 1 ≤ New.towerDeg s := NeZero.pos (New.towerDeg s)
  rw [h_eq]
  have h1 : 1 * (1 * 2) ≤ Module.finrank (New.abelianSubfield k) k * (New.towerDeg s * P.q₀.totient) :=
    Nat.mul_le_mul h_ab_pos (Nat.mul_le_mul h_td_pos h_tot_ge)
  omega

/-- **Named cited input (Dasgupta–Kakde–Silliman–Wang, `arXiv:2310.16399`, Theorem 1.2 under `(A)`
at `ℓ = 2`):** `New.OddPart.LocalizedAnnihilationStatement 2 (P.E s) b` (`dyadic-mainroute-check.md`
§10 eq. (14) verbatim over `ℤ_[2]`: `Θ_b` annihilates `Cl(𝓞_{H_b}[1/2])_{2,-}^\vee`). This is
strictly weaker than DKSW Theorem 1.1 (`BrumerStarkStatement 2`, proved by
`New.OddPart.localizedAnnihilation_of_brumerStark`) AND follows directly from DKSW Theorem 1.2
under `(A)` with `Σ = S_∞ ∪ S_2`, `Σ' = {𝔮}`, `t = 0` (certified unconditionally by
`New.OddPart.not_ramified_of_not_dvd_two_of_hasPrimitiveRoot5040` and
`New.OddPart.isRelSymbol_two_eq_zero_iff_dvd_two`) via the valid under-`(A)` Ritter–Weiss injection
`Cl_Σ^{Σ'}(H_b)_{2,-} ↪ ∇_Σ^{Σ'}(H_b)_{2,-}` — completely bypassing the defective printed non-`(A)`
Proposition 4.7 and Proposition L. Stays an explicit named cited assumption (not discharged). -/
def ERH.DKSWAtTwoInput (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s b : ℕ) [New.ThePrime 2],
    New.OddPart.LocalizedAnnihilationStatement 2 (P.E s) b

/-- **Named cited input (Dasgupta–Kakde, *Ann. of Math.* 197 (2023), Theorem 1.3 at odd `ℓ ≠ 2`):**
`New.OddPart.StrongBrumerStarkStatement ℓ (P.E s) b` (also integrally in
Dasgupta–Kakde–Silliman–Wang, Theorem 1.2), stated verbatim over `ℤ_[ℓ]` on the exact `T`-ray
Pontryagin dual `Cl^T(H_b)^{\vee,-}_ℓ` (`inertiaAwayFrom`, without quotienting by `S_ℓ`). Base
change from `ℤ_[ℓ]` to any finite free `[New.PadicIntegerRing O ℓ]` is proved unconditionally in
`OddClasses.lean`. Stays an explicit named cited assumption (not discharged). -/
def ERH.DasguptaKakdeOddInput (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
    New.OddPart.StrongBrumerStarkStatement ℓ (P.E s) b

/-- **Bundled integral Brumer–Stark input (`GoldbachResearch` PR `#1412` & PR `#1501`
`dyadic-mainroute-check.md` §10 eqs. (11)–(14), Roadmap §10.11):** explicit conjunction of its two
distinct named citations `ERH.DKSWAtTwoInput k` (DKSW `arXiv:2310.16399` Thm. 1.2 at `ℓ = 2`) and
`ERH.DasguptaKakdeOddInput k` (Dasgupta–Kakde *Ann. of Math.* 197 (2023) Thm. 1.3 at odd `ℓ ≠ 2`).
Both remain explicit named cited assumptions (not discharged). -/
def ERH.IntegralBrumerStarkInput (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ERH.DKSWAtTwoInput k ∧ ERH.DasguptaKakdeOddInput k

/-- **ONE named cited Deligne–Ribet / Shintani–Cassou-Noguès input (`GoldbachResearch` PR `#1412`,
`dyadic-deligne-ribet-audit.md` §§1–2, Roadmap §10.11; reduced via Team E `erh-11`'s
`DeligneRibetStatementDegreeOne.of_shintani` + `of_degreeOne_diagonal`):**
asks solely `New.OddPart.ShintaniCongruenceStatement ℓ (maximalRealSubfield (P.E s)) e n` — the
congruence between smoothed Dirichlet series of two integer ray-class functions on the totally real
field `(P.E s)⁺` (with NO CM field, NO quadratic symbol, NO class indicator, and ONLY degree-one
smoothing primes outside a finite set). Every instance `New.OddPart.DeligneRibetStatement ℓ (P.E s)
b e n` follows unconditionally by `ERH.DeligneRibetInput.statement`. -/
def ERH.DeligneRibetInput (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ (P : New.Parameters k) (s ℓ : ℕ) [New.ThePrime ℓ] (e n : ℕ), e ≠ 0 →
    New.OddPart.ShintaniCongruenceStatement ℓ (NumberField.maximalRealSubfield (P.E s)) e n

/-- The cited input in its original form: every instance of `DeligneRibetStatement`. -/
theorem ERH.DeligneRibetInput.statement {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (hDR : ERH.DeligneRibetInput k) (P : New.Parameters k)
    (s ℓ : ℕ) [New.ThePrime ℓ] (b e n : ℕ) (he : e ≠ 0) :
    New.OddPart.DeligneRibetStatement ℓ (P.E s) b e n :=
  New.OddPart.DeligneRibetStatement.of_degreeOne_diagonal he
    (New.OddPart.DeligneRibetStatementDegreeOne.of_shintani (hDR P s ℓ e b he)) n

/-- **UNCONDITIONAL PROOF of `ShintaniCongruenceStatement` for every totally real number field `F`
(Deligne–Ribet *Invent. Math.* 59 (1980), Theorem (0.4) / Cassou-Noguès *Invent. Math.* 51 (1979);
Team E `erh-27` DR-1/DR-2 + `erh-28` DR-3/DR-4/DR-5 `ShintaniCongruence.lean`):**
discharges `ShintaniCongruenceStatement ℓ F e n` unconditionally with zero open hypotheses. -/
theorem New.OddPart.shintaniCongruenceStatement (ℓ : ℕ) [New.ThePrime ℓ] (F : Type) [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] (e n : ℕ) :
    New.OddPart.ShintaniCongruenceStatement ℓ F e n := by
  intro 𝔪 h𝔪 h𝔪ℓ g₀ gₑ hg₀_supp hgₑ_supp hg₀_inv hgₑ_inv hcong
  have hℓ : ℓ.Prime := Fact.out
  have h𝔪_ne_top : 𝔪 ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 F) ∈ Ideal.span {(ℓ : 𝓞 F)} := h𝔪ℓ (htop ▸ Submodule.mem_top)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 h1
    have h_norm := congrArg (Algebra.norm ℤ) hu
    rw [map_one, map_mul, show (ℓ : 𝓞 F) = algebraMap ℤ (𝓞 F) (ℓ : ℤ) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank] at h_norm
    have h_dvd : (ℓ : ℤ) ∣ 1 :=
      (dvd_pow_self (ℓ : ℤ) Module.finrank_pos.ne').trans ⟨Algebra.norm ℤ u, h_norm⟩
    exact hℓ.not_dvd_one (Int.ofNat_dvd.1 h_dvd)
  have hpos_of_posOne {α : 𝓞 F} (hα : New.OddPart.Shintani.PosOne 𝔪 α) (φ : F →+* ℝ) :
      0 < φ (α : F) := by
    let w : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp φ)
    have h_eq : New.OddPart.Shintani.sigO w α = φ (α : F) := by
      change New.OddPart.Shintani.sig w (α : F) = φ (α : F)
      rw [New.OddPart.Shintani.sig_eq_re]
      rcases InfinitePlace.embedding_mk_eq (Complex.ofRealHom.comp φ) with h | h
      · rw [h]; simp
      · rw [h]; simp
    simpa [h_eq] using hα.2 w
  obtain ⟨B, hB⟩ := New.OddPart.Shintani.smoothed_congruence h𝔪 hℓ n e g₀ gₑ
    (fun I hI ↦ by
      rcases hI with rfl | hI
      · have hbot : (⊥ : Ideal (𝓞 F)) ⊔ 𝔪 ≠ ⊤ := by simpa using h𝔪_ne_top
        exact ⟨hg₀_supp ⊥ hbot, hgₑ_supp ⊥ hbot⟩
      · exact ⟨hg₀_supp I hI, hgₑ_supp I hI⟩)
    (fun α I hα ↦ ⟨hg₀_inv α hα.1 (hpos_of_posOne hα) I, hgₑ_inv α hα.1 (hpos_of_posOne hα) I⟩)
    hcong
  have hS_fin : ({𝔮 : New.FinPlace F | 𝔮.q ≤ B} : Set (New.FinPlace F)).Finite := by
    have : NeZero B.factorial := ⟨Nat.factorial_ne_zero B⟩
    refine (New.finite_natCast_mem (K := F) B.factorial).subset fun 𝔮 h𝔮 ↦ ?_
    obtain ⟨k, hk⟩ : 𝔮.q ∣ B.factorial := Nat.dvd_factorial (lt_trans zero_lt_one 𝔮.one_lt_q) h𝔮
    show (B.factorial : 𝓞 F) ∈ 𝔮.asIdeal
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem 𝔮.asIdeal)
  refine ⟨{𝔮 : New.FinPlace F | 𝔮.q ≤ B}, hS_fin, fun 𝔮 h𝔮 h𝔮_prime z₀ zₑ hz₀ hzₑ ↦ ?_⟩
  exact hB 𝔮.asIdeal 𝔮.isPrime h𝔮_prime (not_le.1 h𝔮) z₀ zₑ hz₀ hzₑ

/-- **UNCONDITIONAL DISCHARGE of `ERH.DeligneRibetInput k` for EVERY totally real number field `k`**
(Deligne–Ribet *Invent. Math.* 59 (1980), Theorem (0.4), all primes `ℓ` including `ℓ = 2`, all
positive twists `e ≠ 0`, via Team E `erh-27` + `erh-28` + `erh-11`'s Shintani–Cassou-Noguès
elementary proof). Zero open inputs, standard axioms only! -/
theorem ERH.deligneRibetInput (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : ERH.DeligneRibetInput k :=
  fun P s ℓ _ e n _ ↦
    New.OddPart.shintaniCongruenceStatement ℓ (NumberField.maximalRealSubfield (P.E s)) e n

/-! ### Brumer–Stark Node `I1`: unconditional global integrality of smoothed Stickelberger coefficients -/

namespace New.OddPart

section StickelbergerIntegrality

open Module Polynomial
open scoped Pointwise

/-- Chebotarev degree-one prime matching `𝔮` in `η`, modulo `ℓ ^ b`, and modulo `v ^ M` outside a
finite set `S`. -/
private lemma exists_degreeOne_prime_class_mod {ℓ v : ℕ} [New.ThePrime ℓ] [Fact v.Prime]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] {b M : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hv𝔮 : (v : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
    {S : Set (FinPlace (maximalRealSubfield E))} (hS : S.Finite) :
    ∃ 𝔭 : FinPlace (maximalRealSubfield E), 𝔭 ∉ S ∧ 𝔭.q.Prime ∧ η 𝔭.asIdeal = η 𝔮.asIdeal ∧
      (𝔭.q : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)) ∧
      (𝔭.q : ZMod (v ^ M)) = (𝔮.q : ZMod (v ^ M)) := by
  have hv_prime : v.Prime := Fact.out
  have hℓ_prime : ℓ.Prime := Fact.out
  have : NeZero v := ⟨hv_prime.ne_zero⟩
  have : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have hl₀ : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal := fun h ↦ hη𝔮 (hη.apply_of_dvd 𝔮 h)
  obtain ⟨w₀, rfl⟩ : ∃ w : FinPlace E, w.below (maximalRealSubfield E) = 𝔮 :=
    FinPlace.comap_surjective _ 𝔮
  have hA₀ : New.IsPlaceOver (New.placeOver w₀) (w₀.below (maximalRealSubfield E)) :=
    w₀.isPlaceOver_placeOver.isPlaceOver_below
  obtain ⟨τ, hτ⟩ : ∃ τ : Gal(New.Ω / maximalRealSubfield E),
      New.IsFrob (New.placeOver w₀) (w₀.below (maximalRealSubfield E)).q τ :=
    hA₀.exists_isFrob Gal(New.Ω / maximalRealSubfield E)
  let U : Subgroup Gal(New.Ω / maximalRealSubfield E) :=
    (New.Selmer.cyclotomicKerPlus ℓ E b).toSubgroup ⊓
      (New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (v ^ M)).ker
  have hU_open : IsOpen (U : Set Gal(New.Ω / maximalRealSubfield E)) :=
    (New.Selmer.cyclotomicKerPlus ℓ E b).toOpenSubgroup.isOpen.inter
      (New.isOpen_ker_cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) (N := v ^ M)).out
  have hW_open : IsOpen ((fun σ : Gal(New.Ω / maximalRealSubfield E) ↦ τ⁻¹ * σ) ⁻¹'
      (U : Set Gal(New.Ω / maximalRealSubfield E))) :=
    hU_open.preimage (continuous_const.mul continuous_id)
  have hW_ne : ((fun σ : Gal(New.Ω / maximalRealSubfield E) ↦ τ⁻¹ * σ) ⁻¹'
      (U : Set Gal(New.Ω / maximalRealSubfield E))).Nonempty :=
    ⟨τ, by change τ⁻¹ * τ ∈ U; rw [inv_mul_cancel]; exact one_mem _⟩
  have hS_all : ((S ∪ hη.finite_apply_eq_zero.toFinset) ∪
      {u : FinPlace (maximalRealSubfield E) | (v : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal}).Finite :=
    (hS.union (Finset.finite_toSet _)).union (New.finite_natCast_mem v)
  obtain ⟨𝔭, h𝔭S, h𝔭_prime, A, hA, σ, hσW, hσ_frob, -⟩ := New.chebotarev hW_open hW_ne hS_all
  have h𝔭S' : 𝔭 ∉ S := fun h ↦ h𝔭S (Or.inl (Or.inl h))
  have hη𝔭 : η 𝔭.asIdeal ≠ 0 := fun h ↦ h𝔭S (Or.inl (Or.inr (hη.finite_apply_eq_zero.mem_toFinset.2 h)))
  have hv𝔭 : (v : 𝓞 (maximalRealSubfield E)) ∉ 𝔭.asIdeal := fun h ↦ h𝔭S (Or.inr h)
  have hl𝔭 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔭.asIdeal := fun h ↦ hη𝔭 (hη.apply_of_dvd 𝔭 h)
  have h_fix : ∀ x : E, σ (algebraMap E New.Ω x) = τ (algebraMap E New.Ω x) := by
    obtain ⟨⟨g, hg⟩, -⟩ := hσW.1
    intro x
    have hσ : σ = τ * New.Selmer.toGalPlus E g := by rw [hg, mul_inv_cancel_left]
    rw [hσ]
    change τ (g (algebraMap E New.Ω x)) = _
    rw [g.commutes]
  have h_cyc_ℓ : New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ b) σ =
      New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ b) τ := by
    have h_one : New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (ℓ ^ b)
        (τ⁻¹ * σ) = 1 := hσW.1.2
    rw [map_mul, map_inv, inv_mul_eq_one] at h_one
    exact h_one.symm
  have h_cyc_v : New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (v ^ M) σ =
      New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (v ^ M) τ := by
    have h_one : New.cyclotomicCharMod (Γ := Gal(New.Ω / maximalRealSubfield E)) New.Ω (v ^ M)
        (τ⁻¹ * σ) = 1 := hσW.2
    rw [map_mul, map_inv, inv_mul_eq_one] at h_one
    exact h_one.symm
  have hNℓ₀ : (New.placeOver w₀) ((ℓ ^ b : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA₀.valuation_natCast_eq_one_iff.2 hl₀, one_pow]
  have hNℓ : A ((ℓ ^ b : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA.valuation_natCast_eq_one_iff.2 hl𝔭, one_pow]
  have hNv₀ : (New.placeOver w₀) ((v ^ M : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA₀.valuation_natCast_eq_one_iff.2 hv𝔮, one_pow]
  have hNv : A ((v ^ M : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA.valuation_natCast_eq_one_iff.2 hv𝔭, one_pow]
  refine ⟨𝔭, h𝔭S', h𝔭_prime, ?_, ?_, ?_⟩
  · rcases fix_or_star_of_galPlus (E := E) τ with h_one | h_star
    · rw [hη.apply_eq_one_of_isFrob_of_fix _ hη𝔮 hA₀ hτ h_one,
        hη.apply_eq_one_of_isFrob_of_fix _ hη𝔭 hA hσ_frob fun x ↦ (h_fix x).trans (h_one x)]
    · rw [hη.apply_eq_neg_one_of_isFrob_of_star _ hη𝔮 hA₀ hτ h_star,
        hη.apply_eq_neg_one_of_isFrob_of_star _ hη𝔭 hA hσ_frob fun x ↦ (h_fix x).trans (h_star x)]
  · rw [← hσ_frob.cyclotomicCharMod_eq hNℓ, ← hτ.cyclotomicCharMod_eq hNℓ₀, h_cyc_ℓ]
  · rw [← hσ_frob.cyclotomicCharMod_eq hNv, ← hτ.cyclotomicCharMod_eq hNv₀, h_cyc_v]

/-- **Ramification non-containment of `μ_r` in `E(μ_{ℓ^b})` (`r > [E⁺ : ℚ] + 1`):**
if `𝔮` is an unramified prime of `E⁺` (`η 𝔮 ≠ 0`) above a rational prime `r > [E⁺ : ℚ] + 1`,
then `cyclotomicCharMod r` is nontrivial on `layerKer ℓ E b = Gal(Ω / E(μ_{ℓ^b}))`. -/
private lemma exists_layerKer_cyclotomicCharMod_ne_one {ℓ r : ℕ} [New.ThePrime ℓ] [Fact r.Prime]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hr_mem : (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal)
    (hr_gt : Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    ∃ g ∈ New.OddPart.layerKer ℓ E b,
      New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r g ≠ 1 := by
  classical
  let F := maximalRealSubfield E
  have hr : r.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hr_ge3 : 3 ≤ r := by
    have := Module.finrank_pos (R := ℚ) (M := maximalRealSubfield E)
    omega
  have hl𝔮 : (ℓ : 𝓞 F) ∉ 𝔮.asIdeal := fun h ↦ hη𝔮 (hη.apply_of_dvd 𝔮 h)
  have h2𝔮 : ((2 : ℕ) : 𝓞 F) ∉ 𝔮.asIdeal := fun h ↦ by
    have h_eq : (2 : ℕ) = r := eq_of_natCast_mem_of_natCast_mem hr Nat.prime_two 𝔮 hr_mem h
    omega
  obtain ⟨w, hw_below⟩ : ∃ w : FinPlace E, w.below F = 𝔮 := FinPlace.comap_surjective _ 𝔮
  let A : New.ClosurePlace := New.placeOver w
  have hAw : New.IsPlaceOver A w := w.isPlaceOver_placeOver
  have hA𝔮 : New.IsPlaceOver A 𝔮 := hw_below ▸ hAw.isPlaceOver_below
  have hAr : A (r : New.Ω) < 1 := by
    have h1 := (hA𝔮 (r : 𝓞 F)).2 hr_mem
    simpa using h1
  by_contra h_all
  push Not at h_all
  -- For each `a ∈ (ZMod r)ˣ`, pick `γ a ∈ inertiaGroup Gal(Ω / ℚ) A` with `cycMod r (γ a) = a`.
  have h_ex (a : (ZMod r)ˣ) : ∃ γ : Gal(New.Ω / ℚ), γ ∈ New.inertiaGroup Gal(New.Ω / ℚ) A ∧
      New.cyclotomicCharMod (Γ := Gal(New.Ω / ℚ)) New.Ω r γ = a := by
    have hval_ne : ((a : ZMod r).val) ≠ 0 := by
      intro h0
      have h_z : (a : ZMod r) = 0 := (ZMod.val_eq_zero _).1 h0
      have h_u := a.isUnit
      rw [h_z] at h_u
      have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.2 hr.ne_one
      exact not_isUnit_zero h_u
    have hcop : r.Coprime (a : ZMod r).val :=
      hr.coprime_iff_not_dvd.2 fun hd ↦
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hval_ne) hd) (not_le.2 (ZMod.val_lt _))
    obtain ⟨γ, hγ_in, hγ_cyc⟩ := New.OddPart.exists_inertia_cyclotomicChar_eq hAr hcop
    refine ⟨γ, hγ_in, Units.ext ?_⟩
    have h1 : (New.cyclotomicCharMod (Γ := Gal(New.Ω / ℚ)) New.Ω (r ^ 1) γ : ZMod (r ^ 1)) =
        (((a : ZMod r).val : ℕ) : ZMod (r ^ 1)) := by
      rw [New.cyclotomicCharMod_prime_pow_eq]
      change PadicInt.toZModPow 1 ((New.cyclotomicChar New.Ω r γ : ℤ_[r]ˣ) : ℤ_[r]) = _
      rw [hγ_cyc, map_natCast]
    have h2 := New.cyclotomicCharMod_eq_of_dvd (M := r) (N := r ^ 1) (dvd_of_eq (pow_one r).symm) h1
    simpa [ZMod.natCast_zmod_val] using h2
  choose γ hγ_in hγ_cyc using h_ex
  -- Define `Φ : (ZMod r)ˣ → (F →ₐ[ℚ] New.Ω)` and show it is injective.
  let Φ : (ZMod r)ˣ → (F →ₐ[ℚ] New.Ω) :=
    fun a ↦ (γ a).toAlgHom.comp (IsScalarTower.toAlgHom ℚ F New.Ω)
  have hΦ_inj : Function.Injective Φ := by
    intro a₁ a₂ hΦ
    let δ : Gal(New.Ω / ℚ) := (γ a₁)⁻¹ * γ a₂
    have hδ_in : δ ∈ New.inertiaGroup Gal(New.Ω / ℚ) A :=
      (New.inertiaGroup Gal(New.Ω / ℚ) A).mul_mem
        ((New.inertiaGroup Gal(New.Ω / ℚ) A).inv_mem (hγ_in a₁)) (hγ_in a₂)
    have hδ_fixF : ∀ x : F, δ (algebraMap F New.Ω x) = algebraMap F New.Ω x := by
      intro x
      have hx : γ a₁ (algebraMap F New.Ω x) = γ a₂ (algebraMap F New.Ω x) :=
        congrArg (fun f : F →ₐ[ℚ] New.Ω ↦ f x) hΦ
      change (γ a₁)⁻¹ (γ a₂ (algebraMap F New.Ω x)) = algebraMap F New.Ω x
      rw [← hx]
      exact (γ a₁).symm_apply_apply _
    obtain ⟨δF, hδF⟩ : ∃ δF : Gal(New.Ω / F), ∀ x : New.Ω, δF x = (δ : New.Ω ≃+* New.Ω) x :=
      exists_gal_eq_of_fix (δ : New.Ω ≃+* New.Ω) hδ_fixF
    have hδF_in : δF ∈ New.inertiaGroup Gal(New.Ω / F) A := by
      refine ⟨New.mem_decompGroup_iff.2 fun x ↦ ?_, fun x hx ↦ ?_⟩
      · rw [show δF • x = δ • x from hδF x]; exact New.mem_decompGroup_iff.1 hδ_in.1 x
      · rw [show δF • x = δ • x from hδF x]; exact hδ_in.2 x hx
    -- Show `δF` fixes `E` (else `star` fixes the residue field `𝓞 E ⧸ w` in char `r ≥ 3`, forcing `w.q = 𝔮.q`).
    have hδF_fixE : ∀ x : E, δF (algebraMap E New.Ω x) = algebraMap E New.Ω x := by
      rcases fix_or_star_of_galPlus (E := E) δF with h_one | h_star
      · exact h_one
      · exfalso
        have h_mem_A : ∀ y : New.Ω, δF • y ∈ A ↔ y ∈ A := New.mem_decompGroup_iff.1 hδF_in.1
        have h_lt_iff (y : New.Ω) : A.valuation (δF • y) < 1 ↔ A.valuation y < 1 := by
          by_cases hy : y = 0
          · subst hy; simp [show δF • (0 : New.Ω) = 0 from map_zero δF]
          · have hτy : δF • y ≠ 0 := fun h0 ↦ hy (δF.injective (h0.trans (map_zero δF).symm))
            have h_iff (z : New.Ω) (hz : z ≠ 0) : A.valuation z < 1 ↔ z⁻¹ ∉ A := by
              rw [← not_le, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
                inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff A.valuation).2 hz))]
            rw [h_iff (δF • y) hτy, h_iff y hy, show (δF • y)⁻¹ = δF • y⁻¹ from (map_inv₀ δF y).symm]
            exact not_congr (h_mem_A y⁻¹)
        have hw_star : star w = w := by
          refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
          rw [New.mem_star_place, ← hAw (star x), ← hAw x]
          have h1 := h_lt_iff (algebraMap E New.Ω (x : E))
          have h2 : δF • algebraMap E New.Ω (x : E) = algebraMap E New.Ω ((star x : 𝓞 E) : E) := h_star x
          rwa [h2] at h1
        -- For every `x : 𝓞 E`, `star x - x ∈ w.asIdeal` because `δF ∈ inertiaGroup`.
        have h_star_sub (x : 𝓞 E) : star x - x ∈ w.asIdeal := by
          rw [← hAw (star x - x)]
          have hxA : A.valuation (algebraMap E New.Ω (x : E)) ≤ 1 :=
            A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A x⟩
          have h_in := hδF_in.2 (algebraMap E New.Ω (x : E)) hxA
          rw [pow_one] at h_in
          have h_eq : δF • algebraMap E New.Ω (x : E) - algebraMap E New.Ω (x : E) =
              algebraMap E New.Ω ((star x - x : 𝓞 E) : E) := by
            change δF (algebraMap E New.Ω (x : E)) - algebraMap E New.Ω (x : E) = _
            rw [h_star (x : E)]
            simp [map_sub]
          rwa [h_eq] at h_in
        -- Hence `𝓞 F ⧸ 𝔮 → 𝓞 E ⧸ w` is surjective (as `2` is invertible in char `r ≥ 3`).
        have h_le : 𝔮.asIdeal ≤ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) := by
          rw [← hw_below]; exact le_rfl
        let qMap : 𝓞 F ⧸ 𝔮.asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
          Ideal.quotientMap w.asIdeal (algebraMap (𝓞 F) (𝓞 E)) h_le
        have hqMap_surj : Function.Surjective qMap := by
          intro y
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          have h_sym_mem : (x : E) + star (x : E) ∈ F := by
            show (x : E) + star (x : E) ∈ maximalRealSubfield E
            rw [New.mem_maximalRealSubfield_iff_star_eq]
            simp [add_comm]
          have h_sym_int : IsIntegral ℤ (⟨(x : E) + star (x : E), h_sym_mem⟩ : F) := by
            have h1 : IsIntegral ℤ ((x + star x : 𝓞 E) : E) := (x + star x).2
            exact (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := E)).1 h1
          let u : 𝓞 F := ⟨⟨(x : E) + star (x : E), h_sym_mem⟩, h_sym_int⟩
          have hu_eq : algebraMap (𝓞 F) (𝓞 E) u = x + star x := by
            apply RingOfIntegers.coe_injective
            rfl
          have : 𝔮.asIdeal.IsMaximal := 𝔮.isPrime.isMaximal 𝔮.ne_bot
          let _ : Field (𝓞 F ⧸ 𝔮.asIdeal) := Ideal.Quotient.field 𝔮.asIdeal
          have h2_ne : (Ideal.Quotient.mk 𝔮.asIdeal (2 : 𝓞 F)) ≠ 0 := by
            intro h0
            exact h2𝔮 (by simpa using Ideal.Quotient.eq_zero_iff_mem.1 h0)
          refine ⟨(Ideal.Quotient.mk 𝔮.asIdeal (2 : 𝓞 F))⁻¹ * Ideal.Quotient.mk 𝔮.asIdeal u, ?_⟩
          have h2q : qMap (Ideal.Quotient.mk 𝔮.asIdeal (2 : 𝓞 F)) =
              Ideal.Quotient.mk w.asIdeal (2 : 𝓞 E) := by
            rw [show (2 : 𝓞 F) = ((2 : ℕ) : 𝓞 F) by norm_num, map_natCast, map_natCast,
              show (2 : 𝓞 E) = ((2 : ℕ) : 𝓞 E) by norm_num, map_natCast]
          have h2w_ne : Ideal.Quotient.mk w.asIdeal (2 : 𝓞 E) ≠ 0 := by
            intro h0
            have h1 : (2 : 𝓞 E) ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 h0
            have h3 : ((2 : ℕ) : 𝓞 F) ∈ 𝔮.asIdeal := by
              rw [← hw_below, FinPlace.below, FinPlace.mem_comap, map_natCast]
              simpa using h1
            exact h2𝔮 h3
          have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
          let _ : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
          have h_mul2 : Ideal.Quotient.mk w.asIdeal (2 : 𝓞 E) *
              qMap ((Ideal.Quotient.mk 𝔮.asIdeal (2 : 𝓞 F))⁻¹ * Ideal.Quotient.mk 𝔮.asIdeal u) =
              Ideal.Quotient.mk w.asIdeal (2 : 𝓞 E) * Ideal.Quotient.mk w.asIdeal x := by
            rw [← h2q, ← map_mul, ← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
            have hq_u : qMap (Ideal.Quotient.mk 𝔮.asIdeal u) =
                Ideal.Quotient.mk w.asIdeal (x + star x) := by
              simp [qMap, hu_eq]
            rw [hq_u, h2q, ← map_mul]
            apply Ideal.Quotient.eq.2
            have h_eq : x + star x - (2 : 𝓞 E) * x = star x - x := by ring
            rw [h_eq]
            exact h_star_sub x
          exact mul_left_cancel₀ h2w_ne h_mul2
        have hq_le : w.q ≤ 𝔮.q := by
          have : Finite (𝓞 F ⧸ 𝔮.asIdeal) := by
            have hpos : 0 < 𝔮.q := lt_trans zero_lt_one 𝔮.one_lt_q
            rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hpos
            exact Nat.finite_of_card_ne_zero hpos.ne'
          rw [FinPlace.q, FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply,
            Submodule.cardQuot_apply, Submodule.cardQuot_apply]
          exact Nat.card_le_card_of_surjective qMap hqMap_surj
        have hq_ge : 𝔮.q ≤ w.q := by
          have h_pow : 𝔮.q ^ w.asIdeal.inertiaDeg (𝓞 F) = w.q := by
            rw [← hw_below]; exact (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
          have h_f_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := by
            by_contra h0
            rw [Nat.eq_zero_of_not_pos h0, pow_zero] at h_pow
            have := w.one_lt_q; omega
          rw [← h_pow]
          exact Nat.le_self_pow h_f_pos.ne' _
        have hq_eq : w.q = (w.below F).q := by rw [hw_below]; omega
        exact hη𝔮 (hw_below ▸ hη.apply_of_ramified w hw_star hq_eq)
    obtain ⟨g, hg⟩ : ∃ g : Gal(New.Ω / E), ∀ x : New.Ω, g x = (δF : New.Ω ≃+* New.Ω) x :=
      exists_gal_eq_of_fix (δF : New.Ω ≃+* New.Ω) hδF_fixE
    have hg_in : g ∈ New.inertiaGroup Gal(New.Ω / E) A := by
      refine ⟨New.mem_decompGroup_iff.2 fun x ↦ ?_, fun x hx ↦ ?_⟩
      · change g • x ∈ A ↔ x ∈ A; rw [show g • x = δF • x from hg x]
        exact New.mem_decompGroup_iff.1 hδF_in.1 x
      · rw [show g • x = δF • x from hg x]
        exact hδF_in.2 x hx
    have hNℓ : A ((ℓ ^ b : ℕ) : New.Ω) = 1 := by
      rw [Nat.cast_pow, map_pow, hA𝔮.valuation_natCast_eq_one_iff.2 hl𝔮, one_pow]
    have hg_ker : g ∈ New.OddPart.layerKer ℓ E b :=
      New.cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg_in hNℓ
    have hg_r : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r g = 1 := h_all g hg_ker
    have hδ_r : New.cyclotomicCharMod (Γ := Gal(New.Ω / ℚ)) New.Ω r δ = 1 := by
      have h_eq : New.cyclotomicCharMod (Γ := Gal(New.Ω / ℚ)) New.Ω r δ =
          New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r g :=
        New.cyclotomicCharMod_eq_of_equivariant (j := RingHom.id New.Ω) fun x ↦ by
          change δ x = g x; rw [hg x]; exact (hδF x).symm
      exact h_eq.trans hg_r
    have h_a : a₁⁻¹ * a₂ = 1 := by
      rw [← hγ_cyc a₁, ← hγ_cyc a₂, ← map_inv, ← map_mul]
      exact hδ_r
    exact inv_mul_eq_one.1 h_a
  have h_card : Fintype.card (ZMod r)ˣ ≤ Fintype.card (F →ₐ[ℚ] New.Ω) :=
    Fintype.card_le_of_injective Φ hΦ_inj
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hr, AlgHom.card ℚ F New.Ω] at h_card
  change r - 1 ≤ Module.finrank ℚ (maximalRealSubfield E) at h_card
  omega

/-- Chebotarev split degree-one prime of `E⁺` in the trivial class `(1, 1)` outside a finite set
`S` with `(𝔭.q : ZMod r) ≠ 1`. -/
private lemma exists_degreeOne_prime_one_cyclotomic_ne {ℓ r : ℕ} [New.ThePrime ℓ] [Fact r.Prime]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {g : Gal(New.Ω / E)} (hg_ker : g ∈ New.OddPart.layerKer ℓ E b)
    (hg_r : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r g ≠ 1)
    {S : Set (FinPlace (maximalRealSubfield E))} (hS : S.Finite) :
    ∃ 𝔭 : FinPlace (maximalRealSubfield E), 𝔭 ∉ S ∧ 𝔭.q.Prime ∧ η 𝔭.asIdeal = 1 ∧
      (𝔭.q : ZMod (ℓ ^ b)) = 1 ∧ ¬r ∣ (𝔭.q - 1) := by
  let F := maximalRealSubfield E
  have hr : r.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let U : Subgroup Gal(New.Ω / E) :=
    New.OddPart.layerKer ℓ E b ⊓ (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r).ker
  have hU_open : IsOpen (U : Set Gal(New.Ω / E)) :=
    (isOpen_layerKer (ℓ := ℓ) (E := E) b).out.inter
      (New.isOpen_ker_cyclotomicCharMod (Γ := Gal(New.Ω / E)) (N := r)).out
  have hW_open : IsOpen ((fun σ : Gal(New.Ω / E) ↦ g⁻¹ * σ) ⁻¹' (U : Set Gal(New.Ω / E))) :=
    hU_open.preimage (continuous_const.mul continuous_id)
  have hW_ne : ((fun σ : Gal(New.Ω / E) ↦ g⁻¹ * σ) ⁻¹' (U : Set Gal(New.Ω / E))).Nonempty :=
    ⟨g, by change g⁻¹ * g ∈ U; rw [inv_mul_cancel]; exact one_mem _⟩
  let S_E : Set (FinPlace E) :=
    ((((fun w : FinPlace E ↦ w.below F) ⁻¹' S) ∪ {w : FinPlace E | (ℓ : 𝓞 E) ∈ w.asIdeal}) ∪
      {w : FinPlace E | (r : 𝓞 E) ∈ w.asIdeal}) ∪
      {w : FinPlace E | star w = w ∧ w.q = (w.below F).q}
  have hS_pre : ((fun w : FinPlace E ↦ w.below F) ⁻¹' S).Finite := by
    have h_fib : ∀ v : FinPlace F, {w : FinPlace E | w.below F = v}.Finite := fun v ↦
      Set.finite_of_ncard_ne_zero (by
        have h_efg : ∀ w : FinPlace E, w.below F = v →
            {u : FinPlace E | u.below F = v}.ncard ≠ 0 := fun w hw ↦ by
          have h1 := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
          rw [hw] at h1
          intro h0; rw [h0, zero_mul] at h1
          exact (Module.finrank_pos (R := F) (M := E)).ne' h1.symm
        obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap F E) v
        exact h_efg w hw)
    exact hS.biUnion (fun v _ ↦ h_fib v) |>.subset fun w hw ↦ Set.mem_biUnion hw rfl
  have hS_E : S_E.Finite :=
    ((hS_pre.union (New.finite_natCast_mem ℓ)).union (New.finite_natCast_mem r)).union
      finite_ramified_over_real
  obtain ⟨w, hwS, hw_prime, A, hA, σ, hσW, hσ_frob, -⟩ := New.chebotarev hW_open hW_ne hS_E
  have hwS' : w.below F ∉ S := fun h ↦ hwS (Or.inl (Or.inl (Or.inl h)))
  have hwl : (ℓ : 𝓞 E) ∉ w.asIdeal := fun h ↦ hwS (Or.inl (Or.inl (Or.inr h)))
  have hwr : (r : 𝓞 E) ∉ w.asIdeal := fun h ↦ hwS (Or.inl (Or.inr h))
  have hw_ram : ¬(star w = w ∧ w.q = (w.below F).q) := fun h ↦ hwS (Or.inr h)
  obtain ⟨f, hf⟩ : ∃ f : ℕ, (w.below F).q ^ f = w.q :=
    ⟨_, (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal⟩
  have hq : (w.below F).q = w.q := ((Nat.Prime.pow_eq_iff hw_prime).1 hf).1
  have h_below_iff (m : ℕ) : (m : 𝓞 F) ∈ (w.below F).asIdeal ↔ (m : 𝓞 E) ∈ w.asIdeal := by
    rw [FinPlace.below, FinPlace.mem_comap, map_natCast]
  have hη1 : η (w.below F).asIdeal = 1 :=
    hη.apply_of_split w ((h_below_iff ℓ).not.2 hwl) fun h ↦ hw_ram ⟨h, hq.symm⟩
  have hNℓ : A ((ℓ ^ b : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA.valuation_natCast_eq_one_iff.2 hwl, one_pow]
  have hNr : A (r : New.Ω) = 1 := hA.valuation_natCast_eq_one_iff.2 hwr
  have hσ_ℓ : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) σ = 1 := by
    have h1 : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (g⁻¹ * σ) = 1 := hσW.1
    rw [map_mul, map_inv, hg_ker, inv_one, one_mul] at h1
    exact h1
  have hσ_r : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r σ ≠ 1 := by
    have h1 : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r (g⁻¹ * σ) = 1 := hσW.2
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    rwa [← h1]
  refine ⟨w.below F, hwS', hq ▸ hw_prime, hη1, ?_, ?_⟩
  · rw [hq, ← hσ_frob.cyclotomicCharMod_eq hNℓ, hσ_ℓ, Units.val_one]
  · intro hd
    apply hσ_r
    apply Units.ext
    rw [hσ_frob.cyclotomicCharMod_eq hNr, Units.val_one]
    have h_mod : w.q ≡ 1 [MOD r] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_of_lt w.one_lt_q)).2 (by rwa [← hq])).symm
    simpa [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff w.q 1 r).2 h_mod

/-- **Brumer–Stark Node `I1` (unconditional global integrality of smoothed Stickelberger
coefficients):** for every CM field `E`, prime `ℓ`, layer `b`, quadratic symbol `η`
(`IsRelSymbol ℓ E η`), and smoothing prime `𝔮` of `E⁺` with `η 𝔮 ≠ 0` and residue characteristic
`r > [E⁺ : ℚ] + 1`, the `𝔮`-smoothed partial zeta values `z p - N𝔮 · z (p * q₀⁻¹)` at `s = 0` are
**integers** (`∈ ℤ`). Proved unconditionally from `ShintaniCongruence.smoothed_congruence` at
`n = 0, gₑ = 0`, `New.chebotarev`, and `exists_inertia_cyclotomicChar_eq` (zero open inputs,
standard axioms only). -/
theorem exists_stickelbergerInt {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) :
    ∃ θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ, ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹) := by
  classical
  let F := maximalRealSubfield E
  have hℓ : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hη𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero q₀.2
  -- Extract the unique rational prime `r` below `𝔮` (`r > [F : ℚ] + 1`).
  obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd 𝔮.one_lt_q.ne'
  have : Fact r.Prime := ⟨hr⟩
  have hr_mem : (r : 𝓞 F) ∈ 𝔮.asIdeal := by
    have : 𝔮.asIdeal.IsMaximal := 𝔮.isPrime.isMaximal 𝔮.ne_bot
    let _ : Field (𝓞 F ⧸ 𝔮.asIdeal) := Ideal.Quotient.field 𝔮.asIdeal
    have h_fin : Finite (𝓞 F ⧸ 𝔮.asIdeal) := by
      have hpos : 0 < 𝔮.q := lt_trans zero_lt_one 𝔮.one_lt_q
      rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hpos
      exact Nat.finite_of_card_ne_zero hpos.ne'
    let _ : Fintype (𝓞 F ⧸ 𝔮.asIdeal) := Fintype.ofFinite _
    obtain ⟨q_c, hq_c⟩ := CharP.exists (𝓞 F ⧸ 𝔮.asIdeal)
    have hqc_pos : 0 < q_c := by
      rcases Nat.eq_zero_or_pos q_c with rfl | hp
      · exfalso; have := CharP.charP_to_charZero (𝓞 F ⧸ 𝔮.asIdeal); exact not_finite (𝓞 F ⧸ 𝔮.asIdeal)
      · exact hp
    have hqc_prime : q_c.Prime :=
      (CharP.char_is_prime_or_zero (𝓞 F ⧸ 𝔮.asIdeal) q_c).resolve_right hqc_pos.ne'
    obtain ⟨f, _, hf⟩ := FiniteField.card (𝓞 F ⧸ 𝔮.asIdeal) q_c
    have h_dvd_card : r ∣ q_c ^ (f : ℕ) := by
      rw [← hf, ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact hr_dvd
    have hr_eq : r = q_c := (Nat.prime_dvd_prime_iff_eq hr hqc_prime).1 (hr.dvd_of_dvd_pow h_dvd_card)
    have h0 : ((r : ℕ) : 𝓞 F ⧸ 𝔮.asIdeal) = 0 := by rw [hr_eq]; exact (hq_c.cast_eq_zero_iff q_c).2 dvd_rfl
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h0)
  have hr_gt : Module.finrank ℚ F + 1 < r := hq_char r hr hr_mem
  -- Step 1: from `ShintaniCongruence.smoothed_congruence` at `n = 0, gₑ = 0`, for every prime `v`
  -- there is `B v : ℕ` such that all degree-one `𝔭` with `B v < 𝔭.q` give `v`-integral values.
  obtain ⟨𝔪, h𝔪, h𝔪ℓ, h_supp, h_inv⟩ := hη.exists_class_modulus b
  have h𝔪_ne_top : 𝔪 ≠ ⊤ := by
    intro htop
    have h1 : (1 : 𝓞 F) ∈ Ideal.span {(ℓ : 𝓞 F)} := h𝔪ℓ (htop ▸ Submodule.mem_top)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 h1
    have h_norm := congrArg (Algebra.norm ℤ) hu
    rw [map_one, map_mul, show (ℓ : 𝓞 F) = algebraMap ℤ (𝓞 F) (ℓ : ℤ) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank] at h_norm
    have h_dvd : (ℓ : ℤ) ∣ 1 :=
      (dvd_pow_self (ℓ : ℤ) Module.finrank_pos.ne').trans ⟨Algebra.norm ℤ u, h_norm⟩
    exact hℓ.not_dvd_one (Int.ofNat_dvd.1 h_dvd)
  have hpos_of_posOne {α : 𝓞 F} (hα : New.OddPart.Shintani.PosOne 𝔪 α) (φ : F →+* ℝ) :
      0 < φ (α : F) := by
    let w : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp φ)
    have h_eq : New.OddPart.Shintani.sigO w α = φ (α : F) := by
      change New.OddPart.Shintani.sig w (α : F) = φ (α : F)
      rw [New.OddPart.Shintani.sig_eq_re]
      rcases InfinitePlace.embedding_mk_eq (Complex.ofRealHom.comp φ) with h | h
      · rw [h]; simp
      · rw [h]; simp
    simpa [h_eq] using hα.2 w
  have h_shin (v : ℕ) (hv : v.Prime) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) :
      ∃ B : ℕ, ∀ (𝔭 : FinPlace F) (q_p : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        𝔭.q.Prime → B < 𝔭.q →
        (((q_p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔭.q : ZMod (ℓ ^ b))) →
        (((q_p.2 : ℤˣ) : ℤ) = η 𝔭.asIdeal) →
        CassouNogues.InPowLocal v 0 (z p - (𝔭.q : ℂ) * z (p * q_p⁻¹)) := by
    obtain ⟨B, hB⟩ := New.OddPart.Shintani.smoothed_congruence h𝔪 hv 0 1
      (classInd ℓ η b p) (fun _ ↦ 0)
      (fun I hI ↦ by
        have hI' : I ⊔ 𝔪 ≠ ⊤ := by
          rcases hI with rfl | hI
          · simpa using h𝔪_ne_top
          · exact hI
        refine ⟨?_, rfl⟩
        unfold classInd
        rw [ite_eq_right fun hc ↦ Units.ne_zero p.2 (hc.1.symm.trans (h_supp I hI'))])
      (fun α I hα ↦ by
        obtain ⟨h1, h2⟩ := h_inv α hα.1 (hpos_of_posOne hα)
        refine ⟨?_, rfl⟩
        simp only [classInd, map_mul, h1, one_mul, Nat.cast_mul, h2])
      (fun I ↦ by simp)
    refine ⟨B, fun 𝔭 q_p h𝔭_pr hB_lt hq₁' hq₂' ↦ ?_⟩
    have hz₀ : IsDirichletValue (fun I ↦ (classInd ℓ η b p I : ℂ) *
        if 𝔭.asIdeal ∣ I then 1 - (𝔭.q : ℂ) else 1) 0 (z p - (𝔭.q : ℂ) * z (p * q_p⁻¹)) := by
      have h1 := isDirichletValue_smoothedClassCoeff hq₁' hq₂' hz p
      simp only [neg_zero, Complex.cpow_zero, one_mul] at h1
      exact h1.congr fun I _ ↦ by unfold smoothedClassCoeff; rw [classCoeff_eq_classInd]
    have hz₁ : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {1}ᶜ ∧
        (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) ↦
          (((0 : ℤ) : ℂ) * if 𝔭.asIdeal ∣ I then 1 - (Ideal.absNorm 𝔭.asIdeal : ℂ) else 1) *
            (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧ f (-(1 : ℕ) : ℂ) = 0 :=
      ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ by simp, rfl⟩
    simpa [CassouNogues.InPowLocal] using hB 𝔭.asIdeal 𝔭.isPrime h𝔭_pr hB_lt _ 0 hz₀ hz₁
  -- Uniform bound `B_unif v` over all finitely many `p` for each prime `v`.
  have h_shin_unif (v : ℕ) (hv : v.Prime) :
      ∃ B : ℕ, ∀ (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) (𝔭 : FinPlace F) (q_p : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        𝔭.q.Prime → B < 𝔭.q →
        (((q_p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔭.q : ZMod (ℓ ^ b))) →
        (((q_p.2 : ℤˣ) : ℤ) = η 𝔭.asIdeal) →
        CassouNogues.InPowLocal v 0 (z p - (𝔭.q : ℂ) * z (p * q_p⁻¹)) := by
    choose Bp hBp using h_shin v hv
    refine ⟨Finset.univ.sup Bp, fun p 𝔭 q_p hpr hlt h1 h2 ↦
      hBp p 𝔭 q_p hpr (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ p)) hlt) h1 h2⟩
  -- Helper: `{u : FinPlace F | u.q ≤ B}` is finite.
  have h_fin_le (B : ℕ) : ({u : FinPlace F | u.q ≤ B} : Set (FinPlace F)).Finite := by
    have : NeZero B.factorial := ⟨Nat.factorial_ne_zero B⟩
    refine (New.finite_natCast_mem (K := F) B.factorial).subset fun u hu ↦ ?_
    obtain ⟨k, hk⟩ : u.q ∣ B.factorial := Nat.dvd_factorial (lt_trans zero_lt_one u.one_lt_q) hu
    show (B.factorial : 𝓞 F) ∈ u.asIdeal
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem u.asIdeal)
  -- Step 2: rationality of every `z p` (via one trivial-class degree-one prime `𝔭₁` above `B_unif 2`).
  obtain ⟨B₂, hB₂⟩ := h_shin_unif 2 Nat.prime_two
  obtain ⟨𝔭₁, h𝔭₁_not, h𝔭₁_pr, hη₁, hmod₁⟩ :=
    hη.exists_degreeOne_prime_one b (S := {u : FinPlace F | u.q ≤ B₂}) (h_fin_le B₂)
  have h_rat (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) : ∃ q_r : ℚ, z p = (q_r : ℂ) := by
    obtain ⟨a, c, hc, hac⟩ := hB₂ p 𝔭₁ 1 h𝔭₁_pr (not_le.1 h𝔭₁_not)
      (by simpa using hmod₁.symm) (by simpa using hη₁.symm)
    have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 ↦ hc (h0 ▸ dvd_zero 2)
    have hq1_ne : (1 : ℂ) - (𝔭₁.q : ℂ) ≠ 0 := by
      have h1 : (1 : ℝ) < (𝔭₁.q : ℝ) := mod_cast 𝔭₁.one_lt_q
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    refine ⟨(a : ℚ) / ((c : ℚ) * (1 - (𝔭₁.q : ℚ))), ?_⟩
    simp only [inv_one, mul_one, pow_zero, one_mul] at hac
    have h_lhs : (c : ℂ) * (1 - (𝔭₁.q : ℂ)) * z p = (a : ℂ) := by linear_combination hac
    push_cast
    exact (eq_div_iff (mul_ne_zero hc0 hq1_ne)).2 (by linear_combination h_lhs)
  choose q_rat hq_rat using h_rat
  -- Step 3: for each `p`, `Z_rat p := q_rat p - 𝔮.q * q_rat (p * q₀⁻¹)` has denominator `1`
  -- because `InPowLocal v 0 (Z_rat p)` holds for EVERY prime `v`.
  suffices h_each : ∀ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
      ∃ a : ℤ, (a : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹) by
    choose θ hθ using h_each
    exact ⟨θ, hθ⟩
  intro p
  set Z_rat : ℚ := q_rat p - (𝔮.q : ℚ) * q_rat (p * q₀⁻¹) with hZ_def
  have hZ_C : (Z_rat : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹) := by
    rw [hZ_def, hq_rat p, hq_rat (p * q₀⁻¹)]; push_cast; rfl
  have h_in_all (v : ℕ) (hv : v.Prime) : CassouNogues.InPowLocal v 0 (Z_rat : ℂ) := by
    have : Fact v.Prime := ⟨hv⟩
    obtain ⟨Bv, hBv⟩ := h_shin_unif v hv
    by_cases hvr : v = r
    · -- Case B: `v = r` (residue characteristic of `𝔮`, `r > [F : ℚ] + 1`).
      subst hvr
      obtain ⟨g, hg_ker, hg_r⟩ := exists_layerKer_cyclotomicCharMod_ne_one hη hη𝔮 hr_mem hr_gt
      obtain ⟨𝔭, h𝔭_not, h𝔭_pr, hη𝔭, hmod𝔭, h_ndvd⟩ :=
        exists_degreeOne_prime_one_cyclotomic_ne hη hg_ker hg_r (h_fin_le Bv)
      have h1 := hBv p 𝔭 1 h𝔭_pr (not_le.1 h𝔭_not)
        (by simpa using hmod𝔭.symm) (by simpa using hη𝔭.symm)
      have h2 := hBv (p * q₀⁻¹) 𝔭 1 h𝔭_pr (not_le.1 h𝔭_not)
        (by simpa using hmod𝔭.symm) (by simpa using hη𝔭.symm)
      simp only [inv_one, mul_one] at h1 h2
      have h_comb := (h1.int_mul (-1)).add hr (h2.int_mul (𝔮.q : ℤ))
      have h_alg : (((-1 : ℤ) : ℂ) * (z p - (𝔭.q : ℂ) * z p) +
          ((𝔮.q : ℤ) : ℂ) * (z (p * q₀⁻¹) - (𝔭.q : ℂ) * z (p * q₀⁻¹))) =
          ((𝔭.q - 1 : ℕ) : ℂ) * (Z_rat : ℂ) := by
        rw [hZ_C, Nat.cast_sub (Nat.one_le_of_lt 𝔭.one_lt_q), Nat.cast_one]
        push_cast; ring
      rw [h_alg] at h_comb
      exact h_comb.of_natCast_mul hr h_ndvd
    · -- Case A: `v ≠ r`, so `(v : 𝓞 F) ∉ 𝔮.asIdeal`.
      have hv𝔮 : (v : 𝓞 F) ∉ 𝔮.asIdeal := fun h_mem ↦
        hvr (eq_of_natCast_mem_of_natCast_mem hr hv 𝔮 hr_mem h_mem)
      let den : ℕ := (q_rat (p * q₀⁻¹)).den
      let M : ℕ := multiplicity v den
      let c' : ℕ := den / v ^ M
      have hden_ne : den ≠ 0 := (q_rat (p * q₀⁻¹)).den_nz
      have hden_eq : v ^ M * c' = den := Nat.mul_div_cancel' (pow_multiplicity_dvd v den)
      have hc'_ndvd : ¬v ∣ c' := fun hd ↦ by
        have h_pow : v ^ (M + 1) ∣ den := by rw [pow_succ, ← hden_eq]; exact Nat.mul_dvd_mul_left _ hd
        have := (multiplicity_dvd_iff_le hden_ne).1 h_pow
        omega
      obtain ⟨𝔭, h𝔭_not, h𝔭_pr, hη𝔭, hmod_ℓ, hmod_v⟩ :=
        exists_degreeOne_prime_class_mod (v := v) (M := M) hη hη𝔮 hv𝔮 (h_fin_le Bv)
      have h_at_p := hBv p 𝔭 q₀ h𝔭_pr (not_le.1 h𝔭_not)
        (hq₁.trans hmod_ℓ.symm) (hq₂.trans hη𝔭.symm)
      have h_dvd_vM : ((v ^ M : ℕ) : ℤ) ∣ (𝔭.q : ℤ) - (𝔮.q : ℤ) := by
        have h_z : (((𝔭.q : ℤ) - (𝔮.q : ℤ) : ℤ) : ZMod (v ^ M)) = 0 := by
          push_cast; exact sub_eq_zero.2 hmod_v
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h_z
      obtain ⟨k_diff, hk_diff⟩ := h_dvd_vM
      have h_diff_in : CassouNogues.InPowLocal v 0
          (((𝔭.q : ℂ) - (𝔮.q : ℂ)) * z (p * q₀⁻¹)) := by
        refine ⟨k_diff * (q_rat (p * q₀⁻¹)).num, c', hc'_ndvd, ?_⟩
        rw [hq_rat (p * q₀⁻¹), pow_zero, one_mul]
        have h_q : ((c' : ℚ) * (((𝔭.q : ℤ) - (𝔮.q : ℤ) : ℤ) : ℚ) * q_rat (p * q₀⁻¹)) =
            ((k_diff * (q_rat (p * q₀⁻¹)).num : ℤ) : ℚ) := by
          rw [hk_diff]
          have hden_q : (v ^ M : ℚ) * (c' : ℚ) = (den : ℚ) := by exact_mod_cast hden_eq
          calc (c' : ℚ) * (((((v ^ M : ℕ) : ℤ) * k_diff : ℤ) : ℚ)) * q_rat (p * q₀⁻¹)
              = (k_diff : ℚ) * (q_rat (p * q₀⁻¹) * ((v ^ M : ℚ) * (c' : ℚ))) := by push_cast; ring
            _ = (k_diff : ℚ) * (q_rat (p * q₀⁻¹) * (den : ℚ)) := by rw [hden_q]
            _ = (k_diff : ℚ) * ((q_rat (p * q₀⁻¹)).num : ℚ) := by rw [Rat.mul_den_eq_num]
            _ = ((k_diff * (q_rat (p * q₀⁻¹)).num : ℤ) : ℚ) := by push_cast; ring
        have h_qC := congrArg (Rat.cast (K := ℂ)) h_q
        push_cast at h_qC ⊢
        linear_combination h_qC
      have h_sum := h_at_p.add hv h_diff_in
      have h_eq : (z p - (𝔭.q : ℂ) * z (p * q₀⁻¹)) + ((𝔭.q : ℂ) - (𝔮.q : ℂ)) * z (p * q₀⁻¹) =
          (Z_rat : ℂ) := by rw [hZ_C]; ring
      rwa [h_eq] at h_sum
  have hden_one : Z_rat.den = 1 := by
    by_contra hne
    obtain ⟨v, hv, hvd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨a, c, hc, hac⟩ := h_in_all v hv
    rw [pow_zero, one_mul] at hac
    have hq : (c : ℚ) * Z_rat = (a : ℚ) := by exact_mod_cast hac
    have h_int : (c : ℤ) * Z_rat.num = a * (Z_rat.den : ℤ) := by
      have h1 : ((c : ℚ) * (Z_rat * (Z_rat.den : ℚ))) = (a : ℚ) * (Z_rat.den : ℚ) := by
        rw [← mul_assoc, hq]
      rw [Rat.mul_den_eq_num] at h1
      exact_mod_cast h1
    have h_dvd_z : (Z_rat.den : ℤ) ∣ (c : ℤ) * Z_rat.num := ⟨a, by linarith⟩
    have h_dvd_n : Z_rat.den ∣ c * Z_rat.num.natAbs := by
      rw [← Int.natAbs_natCast Z_rat.den, ← Int.natAbs_natCast c, ← Int.natAbs_mul]
      exact Int.natAbs_dvd_natAbs.2 h_dvd_z
    exact hc (hvd.trans (Z_rat.reduced.symm.dvd_of_dvd_mul_right h_dvd_n))
  refine ⟨Z_rat.num, ?_⟩
  rw [← hZ_C]
  have hq : (Z_rat.num : ℚ) = Z_rat := by
    have := Rat.mul_den_eq_num Z_rat
    rw [hden_one, Nat.cast_one, mul_one] at this
    exact this.symm
  exact_mod_cast hq

/-- **Node `I1` consumer for `T1` (`erh-27`):** eliminates the global Stickelberger integrality
obligation `∃ θ : ... → ℤ, ∀ p, (θ p : ℂ) = z p - 𝔮.q * z (p * q₀⁻¹)` from
`LocalizedAnnihilationStatement ℓ E b` by supplying `(θ, hθ)` unconditionally via
`exists_stickelbergerInt`. -/
theorem LocalizedAnnihilationStatement.of_forall_theta {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type}
    [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (h : ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
      ∀ (z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ), (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
      ∀ (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ),
        (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
      ∀ (B : ℕ) (φ : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
          (splitInertia_star ℓ E)) (x : New.OddPart.layerKer ℓ E b),
        ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, θ p • layerClassInvAct (splitInertia_star ℓ E) p φ x = 0) :
    LocalizedAnnihilationStatement ℓ E b := by
  intro η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz
  obtain ⟨θ, hθ⟩ := exists_stickelbergerInt hη hq₁ hq₂ hq_char hz
  exact ⟨θ, hθ, h η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz θ hθ⟩

/-- **Node `I1` consumer for `T2` (`erh-28`):** eliminates the global Stickelberger integrality
obligation `∃ θ : ... → ℤ, ∀ p, (θ p : ℂ) = z p - 𝔮.q * z (p * q₀⁻¹)` from
`StrongBrumerStarkStatement ℓ E b` by supplying `(θ, hθ)` unconditionally via
`exists_stickelbergerInt`. -/
theorem StrongBrumerStarkStatement.of_forall_theta {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type}
    [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (h : ℓ ≠ 2 → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
      ∀ (z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ), (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
      ∀ (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ),
        (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
      ∀ B₀ : ℕ, ∃ B, B₀ ≤ B ∧
        ∀ (g : Gal(New.Ω / E)) (m : ℕ), 0 < m →
          (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) →
          (∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) →
          ∃ (r : ℕ) (φ : Fin r → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
              (inertiaAwayFrom_star 𝔮)),
            (∀ x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
                (inertiaAwayFrom_star 𝔮),
              ∃ v : Fin r → (ℤ_[ℓ])[X], x = ∑ i, aeval (New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ])
                (b := b) (B := B) (inertiaAwayFrom_conj 𝔮)
                (inertiaAwayFrom_star 𝔮) g) (v i) (φ i)) ∧
            ∃ θ' ∈ New.Selmer.fittingIdeal (New.OddPart.relationsOf
                (New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
                  (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g) φ),
              (X ^ m - 1 : (ℤ_[ℓ])[X]) ∣ θ' - ∑ i : Fin m,
                C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
                  θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ)) :
    StrongBrumerStarkStatement ℓ E b := by
  intro hℓ2 η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz
  obtain ⟨θ, hθ⟩ := exists_stickelbergerInt hη hq₁ hq₂ hq_char hz
  exact ⟨θ, hθ, h hℓ2 η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz θ hθ⟩

/-- **Node `I1` + `A2`/`A9` consumer for `T2` (`erh-28` / `erh-11`):** reduces
`StrongBrumerStarkStatement ℓ E b` directly to intrinsic Fitting-ideal membership
`stickelbergerPoly ∈ New.Selmer.fitt (ℤ_[ℓ])[X] (Module.AEval' G) ⊔ (X ^ m - 1)`
(no `θ` integrality proof, no explicit generating family `φ`, and no explicit lift `θ'`). -/
theorem StrongBrumerStarkStatement.of_fitt_aeval {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type}
    [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (h : ℓ ≠ 2 → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
      ∀ (z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ), (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
      ∀ (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ),
        (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
      ∀ B₀ : ℕ, ∃ B, B₀ ≤ B ∧
        ∀ (g : Gal(New.Ω / E)) (m : ℕ), 0 < m →
          (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) →
          (∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) →
          let G := New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
            (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g
          ∃ (_ : Module.Finite (ℤ_[ℓ])[X] (Module.AEval' G)),
            (∑ i : Fin m,
              C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
                θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ)) ∈
              New.Selmer.fitt (ℤ_[ℓ])[X] (Module.AEval' G) ⊔
                Ideal.span {(X ^ m - 1 : (ℤ_[ℓ])[X])}) :
    StrongBrumerStarkStatement ℓ E b := by
  refine StrongBrumerStarkStatement.of_forall_theta fun hℓ2 η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz θ hθ B₀ ↦ ?_
  obtain ⟨B, hB, h_main⟩ := h hℓ2 η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz θ hθ B₀
  refine ⟨B, hB, fun g m hm hg_gen hg_ord ↦ ?_⟩
  set G := New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
    (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g
  obtain ⟨hfin, hmem⟩ := h_main g m hm hg_gen hg_ord
  have : Module.Finite (ℤ_[ℓ])[X] (Module.AEval' G) := hfin
  obtain ⟨r, ψ, hψ⟩ := Module.Finite.exists_fin (R := (ℤ_[ℓ])[X]) (M := Module.AEval' G)
  let φ : Fin r → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
      (inertiaAwayFrom_star 𝔮) := fun i ↦ (Module.AEval'.of G).symm (ψ i)
  have hφ : ∀ x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
      (inertiaAwayFrom_star 𝔮),
      ∃ v : Fin r → (ℤ_[ℓ])[X], x = ∑ i, aeval G (v i) (φ i) := by
    intro x
    have hx : Module.AEval'.of G x ∈ Submodule.span (ℤ_[ℓ])[X] (Set.range ψ) := by
      rw [hψ]; trivial
    rw [← Fintype.range_linearCombination, LinearMap.mem_range] at hx
    obtain ⟨v, hv⟩ := hx
    refine ⟨v, (Module.AEval'.of G).injective ?_⟩
    rw [← hv, Fintype.linearCombination_apply]
    have hsum : Module.AEval'.of G (∑ i, aeval G (v i) (φ i)) =
        ∑ i, Module.AEval'.of G (aeval G (v i) (φ i)) :=
      map_sum (Module.AEval'.of G).toLinearMap _ _
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ((Module.AEval.of_aeval_smul G (v i) (φ i)).trans (by simp [φ])).symm
  refine ⟨r, φ, hφ, ?_⟩
  exact (exists_mem_fittingIdeal_relationsOf_iff G φ hφ m _).2 hmem

/-- **Node `I1` + `A2`/`A9` group-ring consumer for `T2` (`erh-28` / `erh-11`):** reduces
`StrongBrumerStarkStatement ℓ E b` directly to intrinsic Fitting-ideal membership over ANY
group-ring quotient `R'` with a surjection `f : (ℤ_[ℓ])[X] →+* R'` of kernel `(X ^ m - 1)` acting
compatibly with `layerMinusConj g` on `layerCharsMinus (inertiaAwayFrom_star 𝔮)`. -/
theorem StrongBrumerStarkStatement.of_fitt_ring {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type}
    [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (h : ℓ ≠ 2 → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
      ∀ (z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ), (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
      ∀ (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ),
        (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
      ∀ B₀ : ℕ, ∃ B, B₀ ≤ B ∧
        ∀ (g : Gal(New.Ω / E)) (m : ℕ), 0 < m →
          (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) →
          (∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) →
          let N := New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
            (inertiaAwayFrom_star 𝔮)
          let G := New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
            (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g
          ∃ (R' : Type) (_ : CommRing R') (_ : Module R' N) (_ : Module.Finite R' N)
            (f : (ℤ_[ℓ])[X] →+* R'),
            Function.Surjective f ∧
            (∀ (p : (ℤ_[ℓ])[X]) (x : N), f p • x = aeval G p x) ∧
            RingHom.ker f = Ideal.span {(X ^ m - 1 : (ℤ_[ℓ])[X])} ∧
            f (∑ i : Fin m,
              C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
                θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ)) ∈
              New.Selmer.fitt R' N) :
    StrongBrumerStarkStatement ℓ E b := by
  refine StrongBrumerStarkStatement.of_forall_theta fun hℓ2 η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz θ hθ B₀ ↦ ?_
  obtain ⟨B, hB, h_main⟩ := h hℓ2 η hη 𝔮 q₀ hq₁ hq₂ hq_char z hz θ hθ B₀
  refine ⟨B, hB, fun g m hm hg_gen hg_ord ↦ ?_⟩
  set N := New.OddPart.layerCharsMinus (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
    (inertiaAwayFrom_star 𝔮)
  set G := New.OddPart.layerMinusConj (ℓ := ℓ) (O := ℤ_[ℓ]) (b := b) (B := B)
    (inertiaAwayFrom_conj 𝔮) (inertiaAwayFrom_star 𝔮) g
  obtain ⟨R', hCR, hMod, hFin, f, hf_surj, hf_act, hf_ker, hf_mem⟩ :=
    h_main g m hm hg_gen hg_ord
  let : CommRing R' := hCR
  let : Module R' N := hMod
  have : Module.Finite R' N := hFin
  obtain ⟨r, φ, hφ⟩ := Module.Finite.exists_fin (R := R') (M := N)
  have hφ_aeval : ∀ x : N, ∃ v : Fin r → (ℤ_[ℓ])[X], x = ∑ i, aeval G (v i) (φ i) := by
    intro x
    have hx : x ∈ Submodule.span R' (Set.range φ) := by rw [hφ]; trivial
    rw [← Fintype.range_linearCombination, LinearMap.mem_range] at hx
    obtain ⟨w, hw⟩ := hx
    choose v hv using fun i ↦ hf_surj (w i)
    refine ⟨v, ?_⟩
    rw [← hw, Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hf_act (v i) (φ i), hv i]
  rw [New.Selmer.fitt_eq φ hφ] at hf_mem
  exact ⟨r, φ, hφ_aeval,
    exists_mem_fittingIdeal_relationsOf G φ f hf_surj hf_act hf_ker hf_mem⟩

end StickelbergerIntegrality

end New.OddPart

/-- **M2 Primary Route — UNCONDITIONAL IN DELIGNE–RIBET (`GoldbachResearch` PR `#1412` & PR `#1501`
`dyadic-mainroute-check.md` §10 eqs. (11)–(14), Roadmap §10.11):** for EVERY totally real number
field `k` (abelian or non-abelian, including growing odd conductors), `ERH.Target2_oddClasses k`
follows from **STRICTLY ONE** cited arithmetic input:
- `ERH.IntegralBrumerStarkInput k` (`ERH.DKSWAtTwoInput k ∧ ERH.DasguptaKakdeOddInput k`, i.e.,
  `LocalizedAnnihilationStatement 2` verbatim over `ℤ_[2]` on `Cl(𝓞_{H_b}[1/2])_{2,-}^\vee` from
  DKSW `arXiv:2310.16399` Thm. 1.2 under `(A)` with `Σ = S_∞ ∪ S_2`, `Σ' = {𝔮₁}`, `t = 0` —
  certified unconditionally by `not_ramified_of_not_dvd_two_of_hasPrimitiveRoot5040`, bypassing
  defective printed Prop. 4.7 & Prop. L — together with Dasgupta–Kakde *Ann. of Math.* 197 (2023)
  Thm. 1.3 at odd `ℓ ≠ 2`).

**`ERH.DeligneRibetInput k` is DISCHARGED UNCONDITIONALLY IN LEAN** by `ERH.deligneRibetInput k`
(Shintani–Cassou-Noguès elementary proof: `erh-27` + `erh-28` + `erh-11`). -/
theorem ERH.target2_oddClasses_of_brumerStark (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k]
    (hBS : ERH.IntegralBrumerStarkInput k) :
    ERH.Target2_oddClasses k := by
  let hDR : ERH.DeligneRibetInput k := ERH.deligneRibetInput k
  obtain ⟨hBS₂, hSBS⟩ := hBS
  classical
  set A_L : ℕ := 5
  set B_L : ℕ := 3
  refine ERH.target2_oddClasses_of_two_and_odd_bounds k (A₁ := 9 + A_L) (B₁ := max 3 B_L)
    fun P s t' ↦ ?_
  set E := P.E s
  set S : ℝ := (Module.finrank ℚ E : ℝ) + t' + Real.log ((NumberField.discr E).natAbs : ℕ) + 2
  obtain ⟨ε, hε⟩ := New.OddPart.exists_isRelSymbol E 1
  have h_cc (ℓ : ℕ) [New.ThePrime ℓ] {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
      (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ) (p : (ZMod (ℓ ^ b))ˣ × ℤˣ) :
      (∃ z : ℂ, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 z) ∧
      ∀ e ∈ Finset.Ioo 0 t',
        ∃ z : ℂ, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) (-(e : ℂ)) z :=
    ⟨New.OddPart.exists_isDirichletValue_classCoeff hη b p 0, fun e _ ↦
      New.OddPart.exists_isDirichletValue_classCoeff hη b p (-(e : ℂ))⟩
  have h_rel (e : ℕ) (he : e ∈ Finset.Ioo 0 t') :
      ∃ Lc : ℂ, Lc ≠ 0 ∧
        New.IsDirichletValue (fun I ↦ ((New.OddPart.relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) Lc ∧
        ‖Lc‖ ≤ Real.exp ((A_L : ℝ) * S ^ B_L) := by
    have he0 : e ≠ 0 := (Finset.mem_Ioo.1 he).1.ne'
    have het : e < t' := (Finset.mem_Ioo.1 he).2
    obtain ⟨Lc, hLc⟩ := New.OddPart.exists_isDirichletValue_relChar hε e (-(e : ℂ))
    obtain ⟨h0, hle⟩ := New.OddPart.relChar_neg_natCast_ne_zero_and_norm_le hε he0 hLc
    refine ⟨Lc, h0, hLc, hle.trans ?_⟩
    set D : ℕ := (NumberField.discr E).natAbs
    set d : ℕ := Module.finrank ℚ (maximalRealSubfield E)
    have hD_pos : (1 : ℝ) ≤ D := mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero E)
    have h_logD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD_pos
    have hS_ge2 : 2 ≤ S := by
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
    have he1_le_S : ((e + 1 : ℕ) : ℝ) ≤ S := by
      have : ((e + 1 : ℕ) : ℝ) ≤ (t' : ℝ) := mod_cast het
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E)]
    have hd_le_S : (d : ℝ) ≤ S := by
      have hd_le : d ≤ Module.finrank ℚ E :=
        Nat.le_of_dvd Module.finrank_pos ⟨_, (Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E).symm⟩
      have hd_r : (d : ℝ) ≤ Module.finrank ℚ E := mod_cast hd_le
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t']
    have h_deg_le_S : (Module.finrank ℚ E : ℝ) ≤ S := by
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t']
    have h_logD_le_S : Real.log (D : ℝ) ≤ S := by
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
    have h_fac_le : ((e + 1).factorial : ℝ) ≤ Real.exp (((e + 1 : ℕ) : ℝ) * S) := by
      have h1 : ((e + 1).factorial : ℝ) ≤ (((e + 1 : ℕ) : ℝ)) ^ (e + 1) := by
        exact_mod_cast Nat.factorial_le_pow (e + 1)
      have h2 : (((e + 1 : ℕ) : ℝ)) ≤ Real.exp S :=
        he1_le_S.trans (by linarith [Real.add_one_le_exp S])
      calc ((e + 1).factorial : ℝ) ≤ (((e + 1 : ℕ) : ℝ)) ^ (e + 1) := h1
        _ ≤ (Real.exp S) ^ (e + 1) := pow_le_pow_left₀ (by positivity) h2 _
        _ = Real.exp (((e + 1 : ℕ) : ℝ) * S) := by rw [← Real.exp_nat_mul]
    have h_D_pow : (D : ℝ) ^ (e + 1) ≤ Real.exp (S ^ 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < D by linarith), ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      calc ((e + 1 : ℕ) : ℝ) * Real.log (D : ℝ) ≤ S * S :=
            mul_le_mul he1_le_S h_logD_le_S h_logD_nn (by linarith)
        _ = S ^ 2 := by ring
    have h_fac_pow : ((((e + 1).factorial : ℝ) ^ 2) ^ d) ≤ Real.exp (2 * S ^ 3) := by
      calc ((((e + 1).factorial : ℝ) ^ 2) ^ d)
          ≤ ((Real.exp (((e + 1 : ℕ) : ℝ) * S) ^ 2) ^ d) := by gcongr
        _ = Real.exp (2 * (d : ℝ) * (((e + 1 : ℕ) : ℝ) * S)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ Real.exp (2 * S ^ 3) := by
            refine Real.exp_le_exp.2 ?_
            have h1 : (d : ℝ) * (((e + 1 : ℕ) : ℝ) * S) ≤ S * (S * S) := by
              refine mul_le_mul hd_le_S (mul_le_mul_of_nonneg_right he1_le_S (by linarith))
                (by positivity) (by linarith)
            nlinarith
    have h_exp_deg : Real.exp (2 * (Module.finrank ℚ E : ℝ)) ≤ Real.exp (2 * S) :=
      Real.exp_le_exp.2 (by linarith)
    calc (D : ℝ) ^ (e + 1) * (((e + 1).factorial : ℝ) ^ 2) ^ d * Real.exp (2 * (Module.finrank ℚ E : ℝ))
        ≤ Real.exp (S ^ 2) * Real.exp (2 * S ^ 3) * Real.exp (2 * S) := by gcongr
      _ = Real.exp (S ^ 2 + 2 * S ^ 3 + 2 * S) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp ((A_L : ℝ) * S ^ B_L) := by
          refine Real.exp_le_exp.2 ?_
          dsimp only [A_L, B_L]
          push_cast
          nlinarith [sq_nonneg S]
  have h_one_notMem (v : New.FinPlace (maximalRealSubfield E)) :
      ((1 : ℕ) : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal :=
    New.OddPart.natCast_one_notMem v
  -- For each `e ∈ Ioo 0 t'`, construct `Y e` with size bound and per-prime `(g₁, μ)` valuation bound.
  have h_ex_Y (e : ℕ) (he : e ∈ Finset.Ioo 0 t') :
      ∃ Y : ℕ, Y ≠ 0 ∧
        Real.log (Y : ℝ) ≤ ((9 + A_L : ℕ) : ℝ) * S ^ max 3 B_L ∧
        (∀ [New.ThePrime 2], ∀ (O : Type) [CommRing O] [New.PadicIntegerRing O 2] (ν b₀ : ℕ),
          ∃ b ≥ b₀, ∀ φ ∈ New.OddPart.layerTwistedHoms 2 E O e ν b, Y • φ = 0) ∧
        (∀ (ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 →
          ∀ (O : Type) [CommRing O] [New.PadicIntegerRing O ℓ] (ν b₀ : ℕ),
          ∃ b ≥ b₀, Module.length O (New.OddPart.layerTwistedHoms ℓ E O e ν b) ≤
            IsDiscreteValuationRing.addVal O (Y : O)) := by
    have he0 : e ≠ 0 := (Finset.mem_Ioo.1 he).1.ne'
    have het : e < t' := (Finset.mem_Ioo.1 he).2
    obtain ⟨Lc, hLc0, hLc, hLc_le⟩ := h_rel e he
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : New.ThePrime 2 := ⟨⟩
    obtain ⟨η₂, hη₂⟩ := New.OddPart.exists_isRelSymbol E 2
    obtain ⟨L, hL0, hL_eq⟩ := New.OddPart.exists_rat_value_relChar_of_deligneRibet hη₂ hε he0
      (hDR.statement P s 2 0 e 0 he0) (fun p ↦ (h_cc 2 hη₂ 0 p).1) (fun p ↦ (h_cc 2 hη₂ 0 p).2 e he)
      hLc0 hLc
    have hL : New.IsDirichletValue (fun I ↦ ((New.OddPart.relChar ε e I : ℤ) : ℂ)) (-(e : ℂ)) (L : ℂ) :=
      hL_eq.symm ▸ hLc
    have hL_abs : |(L : ℝ)| ≤ Real.exp ((A_L : ℝ) * S ^ B_L) := by
      have h_n : ‖(L : ℂ)‖ = |(L : ℝ)| := by
        rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      rwa [← h_n, hL_eq]
    obtain ⟨T₁, hT₁, hT₁_mem'⟩ := New.OddPart.exists_finset_relPrimes hε 1 e
    have hT₁_mem (v : New.FinPlace (maximalRealSubfield E)) :
        v.asIdeal ∈ T₁ ↔ (Odd e ∧ ε v.asIdeal = 0) := by
      rw [hT₁_mem' v]
      exact ⟨fun h ↦ h.resolve_left (h_one_notMem v), Or.inr⟩
    have h_sym (ℓ : ℕ) [New.ThePrime ℓ] : ∃ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ,
        New.OddPart.IsRelSymbol ℓ E η ∧
        (∃ T : Finset (Ideal (𝓞 (maximalRealSubfield E))), (∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥) ∧
          ∀ v : New.FinPlace (maximalRealSubfield E), v.asIdeal ∈ T ↔
            ((ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal ∨ (Odd e ∧ ε v.asIdeal = 0))) ∧
        (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, New.IsDirichletValue (New.OddPart.classCoeff ℓ η 0 p) 0 z) ∧
        (∀ p : (ZMod (ℓ ^ 0))ˣ × ℤˣ, ∃ z : ℂ, New.IsDirichletValue (New.OddPart.classCoeff ℓ η 0 p) (-(e : ℂ)) z) := by
      have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
      obtain ⟨η, hη⟩ := New.OddPart.exists_isRelSymbol E ℓ
      obtain ⟨T, hT, hT_mem⟩ := New.OddPart.exists_finset_relPrimes hε ℓ e
      exact ⟨η, hη, ⟨T, hT, hT_mem⟩, fun p ↦ (h_cc ℓ hη 0 p).1, fun p ↦ (h_cc ℓ hη 0 p).2 e he⟩
    obtain ⟨Y, hY_ne, hY_le, hY_val⟩ := New.OddPart.exists_oddClassInt_of_deligneRibet hε he0
      (fun ℓ _ ↦ hDR.statement P s ℓ 0 e 0 he0) h_sym hT₁ hT₁_mem hL0 hL (Real.exp_pos _).le hL_abs
    refine ⟨Y, hY_ne, ?_, ?_, ?_⟩
    · -- `log Y ≤ (9 + A_L) * S ^ max 3 B_L`.
      set D : ℕ := (NumberField.discr E).natAbs
      set d : ℕ := Module.finrank ℚ (maximalRealSubfield E)
      have hD_pos : (1 : ℝ) ≤ D := mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero E)
      have h_logD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD_pos
      have hS_ge2 : 2 ≤ S := by
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
      have hS_ge1 : 1 ≤ S := by linarith
      have hd_le_S : (d : ℝ) ≤ S := by
        have hd_le : d ≤ Module.finrank ℚ E :=
          Nat.le_of_dvd Module.finrank_pos ⟨_, (Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E).symm⟩
        have hd_r : (d : ℝ) ≤ Module.finrank ℚ E := mod_cast hd_le
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t']
      have he1_le_S : ((e + 1 : ℕ) : ℝ) ≤ S := by
        have : ((e + 1 : ℕ) : ℝ) ≤ (t' : ℝ) := mod_cast het
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E)]
      have h_logD1 : Real.log ((D : ℝ) + 1) ≤ S := by
        have h1 : (D : ℝ) + 1 ≤ 2 * (D : ℝ) := by linarith
        have h2 : Real.log ((D : ℝ) + 1) ≤ Real.log (2 * (D : ℝ)) :=
          Real.log_le_log (by linarith) h1
        rw [Real.log_mul (by norm_num) (by linarith)] at h2
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
      have h_logD_le_S : Real.log (D : ℝ) ≤ S := by
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t']
      have hY_pos : (0 : ℝ) < (Y : ℝ) := mod_cast Nat.pos_of_ne_zero hY_ne
      have h_base_pos : (0 : ℝ) < (((D + 1) ^ (8 * d) * D : ℕ) : ℝ) := by
        have : 0 < (D + 1) ^ (8 * d) * D := Nat.mul_pos (pow_pos (by omega) _) (Int.natAbs_pos.2 (NumberField.discr_ne_zero E))
        exact_mod_cast this
      have h_log_step : Real.log (Y : ℝ) ≤
          ((e + 1 : ℕ) : ℝ) * (8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ)) +
            (A_L : ℝ) * S ^ B_L := by
        have h1 := Real.log_le_log hY_pos hY_le
        rw [Real.log_mul (pow_pos h_base_pos _).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
        have h2 : Real.log ((((D + 1) ^ (8 * d) * D : ℕ) : ℝ)) =
            8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ) := by
          push_cast
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
          push_cast; ring
        rwa [h2] at h1
      have h_inner_le : 8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ) ≤ 9 * S ^ 2 := by
        have h1 : 8 * (d : ℝ) * Real.log ((D : ℝ) + 1) ≤ 8 * S * S := by
          have : 0 ≤ Real.log ((D : ℝ) + 1) := Real.log_nonneg (by linarith)
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        nlinarith
      have h_prod_le : ((e + 1 : ℕ) : ℝ) *
          (8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ)) ≤ 9 * S ^ 3 := by
        have h_nn : 0 ≤ 8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ) := by
          have : 0 ≤ Real.log ((D : ℝ) + 1) := Real.log_nonneg (by linarith)
          positivity
        calc ((e + 1 : ℕ) : ℝ) * (8 * (d : ℝ) * Real.log ((D : ℝ) + 1) + Real.log (D : ℝ))
            ≤ S * (9 * S ^ 2) := mul_le_mul he1_le_S h_inner_le h_nn (by linarith)
          _ = 9 * S ^ 3 := by ring
      have h_p1 : S ^ 3 ≤ S ^ max 3 B_L := pow_le_pow_right₀ hS_ge1 (le_max_left _ _)
      have h_p2 : S ^ B_L ≤ S ^ max 3 B_L := pow_le_pow_right₀ hS_ge1 (le_max_right _ _)
      calc Real.log (Y : ℝ)
          ≤ 9 * S ^ 3 + (A_L : ℝ) * S ^ B_L := by linarith
        _ ≤ 9 * S ^ max 3 B_L + (A_L : ℝ) * S ^ max 3 B_L := by gcongr
        _ = ((9 + A_L : ℕ) : ℝ) * S ^ max 3 B_L := by push_cast; ring
    · intro _ O _ _ ν b₀
      obtain ⟨g₁, μ, hμ, hval⟩ := hY_val 2
      have : NeZero 2 := ⟨two_ne_zero⟩
      obtain ⟨T₂, hT₂, hT₂_mem⟩ := New.OddPart.exists_finset_relPrimes hε 2 e
      set Λ₂ : ℚ := (∏ P ∈ T₂, ((1 : ℚ) - (New.OddPart.relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) * L
      have hΛ₂_ne : Λ₂ ≠ 0 := mul_ne_zero (New.OddPart.prod_relEuler_ne_zero hε he0 hT₂) hL0
      have hΛ₂_val : New.IsDirichletValue (fun I ↦ ((η₂ I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ)) (Λ₂ : ℂ) := by
        have h1 := New.OddPart.isDirichletValue_pow_of_relChar hη₂ hε hT₂ hT₂_mem hL
        convert h1 using 1; dsimp only [Λ₂]; push_cast; rfl
      exact New.OddPart.exists_nsmul_eq_zero_of_localizedAnnihilation_deligneRibet
        (fun b ↦ hBS₂ P s b)
        (fun b n ↦ hDR.statement P s 2 b e n he0) hη₂ (fun b p ↦ (h_cc 2 hη₂ b p).1)
        (fun b p ↦ (h_cc 2 hη₂ b p).2 e he) hΛ₂_val hΛ₂_ne g₁ hμ (hval hT₂ hT₂_mem) O ν b₀
    · intro ℓ _ hℓ2 O _ _ ν b₀
      obtain ⟨g₁, μ, hμ, hval⟩ := hY_val ℓ
      have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
      obtain ⟨η, hη⟩ := New.OddPart.exists_isRelSymbol E ℓ
      obtain ⟨T, hT, hT_mem⟩ := New.OddPart.exists_finset_relPrimes hε ℓ e
      set Λ : ℚ := (∏ P ∈ T, ((1 : ℚ) - (New.OddPart.relChar ε e P : ℚ) * (Ideal.absNorm P : ℚ) ^ e)) * L
      have hΛ_ne : Λ ≠ 0 := mul_ne_zero (New.OddPart.prod_relEuler_ne_zero hε he0 hT) hL0
      have hΛ_val : New.IsDirichletValue (fun I ↦ ((η I : ℤ) : ℂ) ^ (e + 1)) (-(e : ℂ)) (Λ : ℂ) := by
        have h1 := New.OddPart.isDirichletValue_pow_of_relChar hη hε hT hT_mem hL
        convert h1 using 1; dsimp only [Λ]; push_cast; rfl
      exact New.OddPart.exists_length_layerTwistedHoms_le_of_strongBrumerStark hℓ2 he0
        (fun b ↦ hSBS P s ℓ hℓ2 b) (fun b n ↦ hDR.statement P s ℓ b e n he0) hη
        (fun b p ↦ (h_cc ℓ hη b p).1) (fun b p ↦ (h_cc ℓ hη b p).2 e he)
        hΛ_val hΛ_ne g₁ hμ (hval hT hT_mem) O ν b₀
  refine ⟨fun e ↦ if he : e ∈ Finset.Ioo 0 t' then (h_ex_Y e he).choose else 1, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [he, ↓reduceDIte]
    exact (h_ex_Y e he).choose_spec.1
  · intro e he
    simp only [he, ↓reduceDIte]
    exact (h_ex_Y e he).choose_spec.2.1
  · intro _ e he
    simp only [he, ↓reduceDIte]
    exact Filter.Eventually.of_forall fun O ↦ (h_ex_Y e he).choose_spec.2.2.1 O
  · intro ℓ _ hℓ2 e he
    simp only [he, ↓reduceDIte]
    exact Filter.Eventually.of_forall fun O ↦ (h_ex_Y e he).choose_spec.2.2.2 ℓ hℓ2 O

end
