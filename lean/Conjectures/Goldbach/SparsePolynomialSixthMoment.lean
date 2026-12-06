import Mathlib

/-!
Sparse polynomial moments and prescribed-sum fibres
====================================================

Self-contained module (no imports besides `Mathlib`).  Root-level theorems, all of them
depending only on `propext`, `Classical.choice` and `Quot.sound`.

General tools
* `DivisorCountRpow` — `τ(n) ≤ C n^ε` for every `ε > 0` and `n > 0`;
* `CubicTripleIdentity` — with `yᵢ = 3c₃xᵢ + c₂`, a triple with `Σx = s` and `ΣP(x) = w` satisfies
  `3(y₁+y₂)(y₂+y₃)(y₃+y₁) = Kfib P s w`;
* `CubicLinearSliceFactor` — on the linear slice `ldiff z = 0` the cubic difference factors;
* `CubicTripleKeyBound` — `|Kfib P s w| ≤ C(P) M³` on the natural range of `(s,w)`.

Fibres
* `PolynomialPairDifferenceFibre` — `#{x,y ∈ A : P(x) − P(y) = T} ≤ 2(k−1) τ(|T|)` for `T ≠ 0`;
* `PolynomialPairDifferenceZeroFibre` — `#{x,y ∈ A : P(x) = P(y)} ≤ k |A|`;
* `CubicTripleFibre` — for a cubic, the triples with prescribed linear sum `s` and prescribed
  `P`-sum `w` number at most `4 τ(|K|)²` when `K = Kfib P s w ≠ 0`;
* `CubicTripleFibreDegenerate` — for `K = 0` the fibre has at most `3 |A|` elements;
* `CubicDegenerateTriples` — the triples with `K = 0` number at most `3 |A|²`;
* `CubicLinearSliceCollision` — cubic collisions on the linear slice with `P`-difference `l ≠ 0`
  number at most `8 τ₃(|l|)`;
* `CubicLinearSliceCollisionZero` — at `l = 0` they number at most `3 |A|²`;
* `QuadraticTripleFibreConic` — triples with `Σx = s`, `Σx² = q` inject into the integer points of
  the conic `3X² + Y² = 6q − 2s²`.

Moments
* `SparsePolynomialFourthMoment` — `∫₀¹ |Σ_{x∈A} e(α P(x))|⁴ dα ≤ C M^ε |A|²`, any `deg P ≥ 2`;
* `SparsePolynomialSixthMoment` — `∫₀¹ |Σ_{x∈A} e(α P(x))|⁶ dα ≤ C M^ε |A|⁴`, any `deg P ≥ 2`;
* `SparseCubicTwoParamSixthMoment` — `#{(a,b) ∈ A³×A³ : Σa = Σb, ΣP(a) = ΣP(b)} ≤ C M^ε |A|³`
  for a cubic;
* `SparseQuadraticTwoParamSixthMoment` / `SparseGeneralQuadraticTwoParamSixthMoment` — the same
  for the pure / a general quadratic, conditional on `r(n) := #{(X,Y) : 3X² + Y² = n} ≤ 2τ(|n|)+1`.

Here `Kfib P s w = S³ − V` with `S = 3 c₃ s + 3 c₂` and
`V = 27 c₃² w − (9 c₃ c₁ − 3 c₂²) S − 3 (27 c₃² c₀ − 9 c₃ c₁ c₂ + 2 c₂³)`, the quantity produced by
the identity `27 c₃² P(x) = y³ + λ y + μ`, `y = 3 c₃ x + c₂`, together with
`(y₁+y₂+y₃)³ − Σ yᵢ³ = 3 (y₁+y₂)(y₂+y₃)(y₃+y₁)`.
-/

namespace Conjectures.Goldbach.SparsePolynomialSixthMomentAux

open Complex MeasureTheory Polynomial


/-! ### Stage 1 of the Hua's-lemma formalisation: orthogonality of `e(α m)` on `[0,1]`. -/

lemma hasDerivAt_exp_mul (c : ℂ) (α : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (α : ℂ)) * c) α := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 α := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun z : ℂ => c * z) (c * 1) ((α : ℂ)) := (hasDerivAt_id _).const_mul c
  have h3 : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
      (Complex.exp (c * (α : ℂ)) * (c * 1)) ((α : ℂ)) :=
    (Complex.hasDerivAt_exp (c * (α : ℂ))).comp _ h2
  have h4 := h3.comp α h1
  convert h4 using 1
  · ext t
    simp
  · ring

lemma integral_exp_mul (c : ℂ) :
    (∫ α in (0 : ℝ)..(1 : ℝ), Complex.exp (c * (α : ℂ))) =
      if c = 0 then 1 else c⁻¹ * (Complex.exp c - 1) := by
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    have hF : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (α : ℂ))) α := by
      intro α _
      have h := (hasDerivAt_exp_mul c α).const_mul c⁻¹
      convert h using 1
      calc Complex.exp (c * (α : ℂ))
          = Complex.exp (c * (α : ℂ)) * (c⁻¹ * c) := by rw [inv_mul_cancel₀ hc, mul_one]
        _ = c⁻¹ * (Complex.exp (c * (α : ℂ)) * c) := by ring
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    simp only [ofReal_zero, mul_zero, ofReal_one, mul_one] at h
    rw [h]
    simp only [Complex.exp_zero]
    ring

lemma integral_exp_two_pi_mul_I_int (m : ℤ) :
    (∫ α in (0 : ℝ)..(1 : ℝ), Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) =
      if m = 0 then 1 else 0 := by
  set c : ℂ := 2 * ↑Real.pi * Complex.I * (m : ℂ)
  have hrew : ∀ α : ℝ, Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) =
      Complex.exp (c * (α : ℂ)) := by
    intro α
    congr 1 <;> dsimp [c] <;> ring
  have hmain : (∫ α in (0 : ℝ)..(1 : ℝ),
      Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) =
      (∫ α in (0 : ℝ)..(1 : ℝ), Complex.exp (c * (α : ℂ))) := by
    refine intervalIntegral.integral_congr (fun α _ => hrew α)
  rw [hmain, integral_exp_mul]
  by_cases hm : m = 0
  · subst hm
    simp [c]
  · have hc : c ≠ 0 := by
      intro h0
      apply hm
      have h1 : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
        have h2 : (2 : ℂ) * ↑Real.pi ≠ 0 := by
          simp [Real.pi_ne_zero]
        exact mul_ne_zero h2 Complex.I_ne_zero
      have h3 : (m : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_left h1
      exact_mod_cast h3
    have hexp : Complex.exp c = 1 := by
      dsimp [c]
      have : (2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [if_neg hc, hexp]
    simp [hm]

/-! ### Stage 2: the eighth moment is the number of eight-tuples with equal value sums. -/

open Finset

lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  have hf' : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioc a b) volume := by
    intro i hi
    have h := hf i hi
    unfold IntervalIntegrable at h
    exact h.1
  simp only [intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_finsetSum s (fun i hi => hf' i hi)

lemma sum_pow_four {α : Type*} (B : Finset α) (f : α → ℂ) :
    ((∑ z ∈ B, f z) ^ 4 : ℂ) = ∑ z ∈ (B.product B).product (B.product B),
      (f z.1.1 * f z.1.2 * f z.2.1 * f z.2.2 : ℂ) := by
  have h1 : ((∑ z ∈ B, f z) ^ 4 : ℂ) =
      (((∑ z ∈ B, f z) * (∑ z ∈ B, f z)) *
        ((∑ z ∈ B, f z) * (∑ z ∈ B, f z))) := by ring
  have h2 : (∑ z ∈ B, f z) * (∑ z ∈ B, f z) = ∑ p ∈ B.product B, f p.1 * f p.2 := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product B B (fun p : α × α => f p.1 * f p.2)]
    rfl
  rw [h1, h2, Finset.sum_mul_sum, ← Finset.sum_product (B.product B) (B.product B)
    (fun p : (α × α) × (α × α) => f p.1.1 * f p.1.2 * (f p.2.1 * f p.2.2))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

noncomputable def eP (P : Polynomial ℤ) (x : ℕ) (α : ℝ) : ℂ :=
  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ((P.eval (x : ℤ) : ℤ) : ℂ) * (α : ℂ))

lemma conj_eP (P : Polynomial ℤ) (x : ℕ) (α : ℝ) :
    (starRingEnd ℂ) (eP P x α) = Complex.exp (-(2 : ℂ) * ↑Real.pi * Complex.I *
      ((P.eval (x : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
  dsimp [eP]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma eP_mul_conj (P : Polynomial ℤ) (x y : ℕ) (α : ℝ) :
    eP P x α * (starRingEnd ℂ) (eP P y α) =
      Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I *
        (((P.eval (x : ℤ) - P.eval (y : ℤ) : ℤ)) : ℂ) * (α : ℂ)) := by
  calc eP P x α * (starRingEnd ℂ) (eP P y α)
      = Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ((P.eval (x : ℤ) : ℤ) : ℂ) * (α : ℂ)) *
        Complex.exp (-(2 : ℂ) * ↑Real.pi * Complex.I * ((P.eval (y : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
          rw [eP, conj_eP]
    _ = Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I *
        (((P.eval (x : ℤ) - P.eval (y : ℤ) : ℤ)) : ℂ) * (α : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring

lemma norm_sq_sum_eP (P : Polynomial ℤ) (A : Finset ℕ) (α : ℝ) :
    ((‖∑ x ∈ A, eP P x α‖ ^ 2 : ℝ) : ℂ) =
      ∑ z ∈ A.product A, eP P z.1 α * (starRingEnd ℂ) (eP P z.2 α) := by
  have h : ((‖∑ x ∈ A, eP P x α‖ ^ 2 : ℝ) : ℂ) =
      (∑ x ∈ A, eP P x α) * (starRingEnd ℂ) (∑ x ∈ A, eP P x α) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [h, map_sum, Finset.sum_mul_sum]
  exact (Finset.sum_product A A (fun p : ℕ × ℕ => eP P p.1 α * (starRingEnd ℂ) (eP P p.2 α))).symm

lemma sum_product_eq_sum_shift {A : Finset ℤ} {M : ℤ} (F G : ℤ → ℤ → ℂ)
    (hFG : ∀ h x, F (x + h) x = G h x)
    (hM : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ Finset.Icc (-M) M) :
    (∑ z ∈ A.product A, F z.1 z.2) =
      ∑ h ∈ Finset.Icc (-M) M, ∑ x ∈ A.filter (fun x => x + h ∈ A), G h x := by
  classical
  have hmain : (∑ t ∈ (Finset.Icc (-M) M).sigma (fun h => A.filter (fun x => x + h ∈ A)),
        G t.1 t.2) = ∑ z ∈ A.product A, F z.1 z.2 := by
    refine Finset.sum_bij (s := (Finset.Icc (-M) M).sigma (fun h => A.filter (fun x => x + h ∈ A)))
      (t := A.product A) (f := fun t : (h : ℤ) × ℤ => G t.1 t.2)
      (g := fun z : ℤ × ℤ => F z.1 z.2) (fun (t : (h : ℤ) × ℤ) _ => (t.2 + t.1, t.2)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_sigma, Finset.mem_filter] at ht
      exact Finset.mem_product.mpr ⟨ht.2.2, ht.2.1⟩
    · intro t₁ _ t₂ _ h
      have h2 : t₁.2 = t₂.2 := (Prod.ext_iff.mp h).2
      have h1 : t₁.1 = t₂.1 := by
        have hx := (Prod.ext_iff.mp h).1
        rw [h2] at hx
        linarith
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      refine ⟨⟨p.1 - p.2, p.2⟩, ?_, ?_⟩
      · have hmem := hM p.1 hp'.1 p.2 hp'.2
        rw [Finset.mem_Icc] at hmem
        have hadd : p.2 + (p.1 - p.2) = p.1 := by ring
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hmem.1, hmem.2⟩, hp'.2, by rw [hadd]; exact hp'.1⟩
      · ext
        · simp
        · simp
    · intro t _
      exact (hFG t.1 t.2).symm
  rw [← hmain, Finset.sum_sigma]

lemma normSq_sum_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, z i) ≤ (s.card : ℝ) * ∑ i ∈ s, Complex.normSq (z i) := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => (z i).re) (fun _ => (1 : ℝ))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => (z i).im) (fun _ => (1 : ℝ))
  simp only [mul_one, one_mul, one_pow] at h1 h2
  have hcard : (∑ _i ∈ s, (1 : ℝ)) = (s.card : ℝ) := by simp
  rw [hcard] at h1 h2
  have hns : Complex.normSq (∑ i ∈ s, z i) =
      (∑ i ∈ s, (z i).re) ^ 2 + (∑ i ∈ s, (z i).im) ^ 2 := by
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    ring
  have hns2 : (∑ i ∈ s, Complex.normSq (z i)) = ∑ i ∈ s, ((z i).re ^ 2 + (z i).im ^ 2) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.normSq_apply]
    ring
  have hadd : (∑ i ∈ s, ((z i).re ^ 2 + (z i).im ^ 2)) =
      (∑ i ∈ s, (z i).re ^ 2) + ∑ i ∈ s, (z i).im ^ 2 :=
    Finset.sum_add_distrib (s := s) (f := fun i => (z i).re ^ 2) (g := fun i => (z i).im ^ 2)
  rw [hns, hns2, hadd]
  linarith

noncomputable def eZ (m : ℤ) (α : ℝ) : ℂ :=
  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ) * (α : ℂ))

lemma eZ_add (m n : ℤ) (α : ℝ) : eZ (m + n) α = eZ m α * eZ n α := by
  dsimp [eZ]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma conj_eZ (m : ℤ) (α : ℝ) : (starRingEnd ℂ) (eZ m α) = eZ (-m) α := by
  dsimp [eZ]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, map_intCast, map_neg, Int.cast_neg, Complex.conj_ofReal,
    Complex.conj_I]
  ring

lemma eZ_sub (m n : ℤ) (α : ℝ) : eZ (m - n) α = eZ m α * (starRingEnd ℂ) (eZ n α) := by
  rw [sub_eq_add_neg, eZ_add, conj_eZ]

noncomputable def ePZ (P : Polynomial ℤ) (x : ℤ) (α : ℝ) : ℂ := eZ (P.eval x) α

lemma ePZ_mul_conj (P : Polynomial ℤ) (x y : ℤ) (α : ℝ) :
    ePZ P x α * (starRingEnd ℂ) (ePZ P y α) = eZ (P.eval x - P.eval y) α :=
  (eZ_sub (P.eval x) (P.eval y) α).symm

lemma norm_sq_sum {A : Finset ℤ} (f : ℤ → ℂ) :
    ((‖∑ x ∈ A, f x‖ ^ 2 : ℝ) : ℂ) = ∑ z ∈ A.product A, f z.1 * (starRingEnd ℂ) (f z.2) := by
  have h : ((‖∑ x ∈ A, f x‖ ^ 2 : ℝ) : ℂ) =
      (∑ x ∈ A, f x) * (starRingEnd ℂ) (∑ x ∈ A, f x) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [h, map_sum, Finset.sum_mul_sum]
  exact (Finset.sum_product A A (fun p : ℤ × ℤ => f p.1 * (starRingEnd ℂ) (f p.2))).symm

/-- The admissible shift set: `x` and `x + h` both in `Icc 1 N`. -/
def Ah (N : ℕ) (h : ℤ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun x => x + h ∈ Finset.Icc (1 : ℤ) (N : ℤ))

/-- The second difference `Δ_l Δ_h P(x)`. -/
def ddP (P : Polynomial ℤ) (h l x : ℤ) : ℤ :=
  (P.eval (x + l + h) - P.eval (x + l)) - (P.eval (x + h) - P.eval x)

lemma norm_sq_interval_eq_sum_shifts (P : Polynomial ℤ) (N : ℕ) (α : ℝ) :
    ((‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ x ∈ Ah N h, ePZ P (x + h) α * (starRingEnd ℂ) (ePZ P x α) := by
  rw [norm_sq_sum]
  simp only [Ah]
  refine sum_product_eq_sum_shift (fun x y => ePZ P x α * (starRingEnd ℂ) (ePZ P y α))
    (fun h x => ePZ P (x + h) α * (starRingEnd ℂ) (ePZ P x α)) (fun _ _ => rfl) ?_
  intro x hx y hy
  rw [Finset.mem_Icc] at hx hy ⊢
  omega

lemma integral_re_interval (f : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, (f x).re) = (∫ x in a..b, f x).re := by
  have h1 := integral_re (f := f) (μ := volume.restrict (Set.Ioc a b)) hf.1
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact h1

/-- The count of four-tuples with a prescribed value of the signed sum. -/
def rfun (P : Polynomial ℤ) (A : Finset ℤ) (w : ℤ) : ℕ :=
  (((A.product A).product (A.product A)).filter
    (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
      (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = w)).card

set_option maxHeartbeats 800000 in
lemma integral_eZ_mul_norm_pow_four (P : Polynomial ℤ) (A : Finset ℤ) (m : ℤ) :
    (∫ α in (0 : ℝ)..(1 : ℝ), eZ m α * ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ)) =
      ((rfun P A (-m) : ℕ) : ℂ) := by
  classical
  have h4 : ∀ α : ℝ, ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ) =
      ∑ z ∈ (A.product A).product (A.product A),
        eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α := by
    intro α
    have hpow : ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ) =
        (((‖∑ x ∈ A, ePZ P x α‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by push_cast; ring
    rw [hpow, norm_sq_sum]
    have hsum : (∑ z ∈ A.product A, ePZ P z.1 α * (starRingEnd ℂ) (ePZ P z.2 α)) =
        ∑ z ∈ A.product A, eZ (P.eval z.1 - P.eval z.2) α :=
      Finset.sum_congr rfl (fun z _ => ePZ_mul_conj P z.1 z.2 α)
    rw [hsum, sq, Finset.sum_mul_sum, ← Finset.sum_product (A.product A) (A.product A)
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
        eZ (P.eval p.1.1 - P.eval p.1.2) α * eZ (P.eval p.2.1 - P.eval p.2.2) α)]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [← eZ_add]
  have hint : ∀ z ∈ (A.product A).product (A.product A),
      IntervalIntegrable (fun α : ℝ =>
        eZ (m + ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2))) α) volume 0 1 := by
    intro z _
    apply Continuous.intervalIntegrable
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hmain : (∫ α in (0 : ℝ)..(1 : ℝ), eZ m α * ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ)) =
      ∑ z ∈ (A.product A).product (A.product A),
        ∫ α in (0 : ℝ)..(1 : ℝ),
          eZ (m + ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2))) α := by
    have hcongr : (fun α : ℝ => eZ m α * ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ)) =
        (fun α : ℝ => ∑ z ∈ (A.product A).product (A.product A),
          eZ (m + ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2))) α) := by
      funext α
      rw [h4 α, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [← eZ_add]
    rw [show (fun α : ℝ => eZ m α * ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ)) =
        (fun α : ℝ => ∑ z ∈ (A.product A).product (A.product A),
          eZ (m + ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2))) α) from hcongr]
    exact intervalIntegral_finset_sum _ _ (by norm_num) hint
  rw [hmain]
  have hterm : ∀ z ∈ (A.product A).product (A.product A),
      (∫ α in (0 : ℝ)..(1 : ℝ),
          eZ (m + ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2))) α) =
        if (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = -m then (1 : ℂ) else 0 := by
    intro z _
    dsimp [eZ]
    rw [integral_exp_two_pi_mul_I_int]
    by_cases h : (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = -m
    · have hsub : m + ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) = 0 := by
        linarith
      simp [hsub, h]
    · have hsub : m + ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) ≠ 0 := by
        intro h0
        apply h
        linarith
      simp [hsub, h]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_boole]
  rfl

lemma continuous_eZ (m : ℤ) : Continuous (fun α : ℝ => eZ m α) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

lemma continuous_fsum {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) (f : ι → ℝ → M) (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : ℝ => ∑ i ∈ s, f i a) :=
  continuous_multiset_sum s.val h

lemma continuous_sum_ePZ (P : Polynomial ℤ) (A : Finset ℤ) :
    Continuous (fun α : ℝ => ∑ x ∈ A, ePZ P x α) :=
  continuous_fsum A (fun x => ePZ P x) (fun x _ => continuous_eZ (P.eval x))

open Polynomial

lemma shift_poly_ne_zero (P : Polynomial ℤ) (δ T : ℤ) (hδ : δ ≠ 0) (hd : 2 ≤ P.natDegree) :
    P.comp (X + C δ) - P - C T ≠ 0 := by
  intro hR
  have heval : ∀ x : ℤ, P.eval (x + δ) = P.eval x + T := by
    intro x
    have h1 := congrArg (fun q : Polynomial ℤ => q.eval x) hR
    simp only [eval_sub, eval_comp, eval_add, eval_C, eval_X, eval_zero] at h1
    linarith
  have hk : ∀ k : ℕ, P.eval ((k : ℤ) * δ) = P.eval 0 + (k : ℤ) * T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := heval ((k : ℤ) * δ)
      have hcast : ((k + 1 : ℕ) : ℤ) * δ = (k : ℤ) * δ + δ := by push_cast; ring
      have hcast2 : ((k + 1 : ℕ) : ℤ) * T = (k : ℤ) * T + T := by push_cast; ring
      rw [hcast, hcast2]
      linarith
  have hEeval : ∀ k ∈ Finset.range (P.natDegree + 1),
      (C δ * P - C (δ * P.eval 0) - C T * X).eval ((k : ℤ) * δ) = 0 := by
    intro k _
    have h := hk k
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    linear_combination δ * h
  have hinj : Function.Injective (fun k : ℕ => (k : ℤ) * δ) := by
    intro a b hab
    exact_mod_cast (mul_right_cancel₀ hδ hab)
  have hdegE : (C δ * P - C (δ * P.eval 0) - C T * X).natDegree ≤ P.natDegree := by
    have h1 : (C δ * P - C (δ * P.eval 0) - C T * X).natDegree ≤
        max (max (C δ * P).natDegree (C (δ * P.eval 0)).natDegree) (C T * X).natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (le_max_right _ _))
      exact (natDegree_sub_le _ _).trans (le_max_left _ _)
    have h2 : (C δ * P).natDegree ≤ P.natDegree := natDegree_C_mul_le δ P
    have h3 : (C (δ * P.eval 0)).natDegree ≤ P.natDegree := by
      rw [natDegree_C]; exact Nat.zero_le _
    have h4 : (C T * X).natDegree ≤ P.natDegree := by
      refine (natDegree_C_mul_le T X).trans ?_
      rw [natDegree_X]; omega
    exact h1.trans (max_le (max_le h2 h3) h4)
  have hE0 : C δ * P - C (δ * P.eval 0) - C T * X = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      (Finset.image (fun k : ℕ => (k : ℤ) * δ) (Finset.range (P.natDegree + 1))) ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk', rfl⟩
      exact hEeval k hk'
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      omega
  have hEq : C δ * P = C (δ * P.eval 0) + C T * X := by linear_combination hE0
  have hdeg1 : (C δ * P).natDegree = P.natDegree := natDegree_C_mul hδ
  have hdeg2 : (C (δ * P.eval 0) + C T * X).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    refine max_le ?_ ?_
    · rw [natDegree_C]; exact Nat.zero_le _
    · exact (natDegree_C_mul_le T X).trans natDegree_X_le
  rw [hEq] at hdeg1
  omega

lemma card_le_image_card_mul {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (K : ℕ)
    (h : ∀ b, (s.filter (fun a => f a = b)).card ≤ K) :
    s.card ≤ (s.image f).card * K := by
  rw [Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem f hx)]
  calc ∑ b ∈ s.image f, (s.filter (fun a => f a = b)).card
      ≤ ∑ _b ∈ s.image f, K := Finset.sum_le_sum (fun b _ => h b)
    _ = (s.image f).card * K := by simp

lemma card_le_fiber_mul {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (t : Finset β)
    (K : ℕ) (hmem : ∀ x ∈ s, f x ∈ t) (hfib : ∀ b, (s.filter (fun x => f x = b)).card ≤ K) :
    s.card ≤ t.card * K := by
  refine (card_le_image_card_mul s f K hfib).trans ?_
  exact Nat.mul_le_mul_right K (Finset.card_le_card (fun b hb => by
    rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
    exact hmem x hx))

lemma card_le_of_eval_sub_eq_Z (P : Polynomial ℤ) (δ T : ℤ) (hδ : δ ≠ 0)
    (hd : 2 ≤ P.natDegree) (S : Finset ℤ)
    (hS : ∀ x ∈ S, P.eval (x + δ) - P.eval x = T) :
    S.card ≤ P.natDegree := by
  have hR : P.comp (X + C δ) - P - C T ≠ 0 := shift_poly_ne_zero P δ T hδ hd
  have hsub : Multiset.Subset S.val (P.comp (X + C δ) - P - C T).roots := by
    intro x hx
    have hx' : x ∈ S := Finset.mem_coe.mp hx
    rw [Polynomial.mem_roots hR]
    simp only [Polynomial.IsRoot, eval_sub, eval_comp, eval_add, eval_C, eval_X]
    linarith [hS x hx']
  have h2 : (P.comp (X + C δ) - P - C T).natDegree ≤ P.natDegree := by
    have ha : (P.comp (X + C δ) - P - C T).natDegree ≤
        max (max (P.comp (X + C δ)).natDegree P.natDegree) (C T).natDegree := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (le_max_right _ _))
      exact (natDegree_sub_le _ _).trans (le_max_left _ _)
    have hb : (P.comp (X + C δ)).natDegree ≤ P.natDegree := by
      refine (natDegree_comp_le).trans ?_
      rw [natDegree_X_add_C, mul_one]
    have hc : (C T).natDegree ≤ P.natDegree := by rw [natDegree_C]; exact Nat.zero_le _
    exact ha.trans (max_le (max_le hb le_rfl) hc)
  exact (Polynomial.card_le_degree_of_subset_roots
    (p := P.comp (X + C δ) - P - C T) hsub).trans h2

lemma card_shift_le_Z (P : Polynomial ℤ) (δ T : ℤ) (hδ : δ ≠ 0) (hd : 2 ≤ P.natDegree)
    (A : Finset ℤ) :
    (A.filter (fun x : ℤ => P.eval (x + δ) - P.eval x = T)).card ≤ P.natDegree :=
  card_le_of_eval_sub_eq_Z P δ T hδ hd
    (A.filter (fun x : ℤ => P.eval (x + δ) - P.eval x = T))
    (fun x hx => (Finset.mem_filter.mp hx).2)

lemma fiber_card_le_Z (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (A : Finset ℤ) (c : ℤ) :
    (A.filter (fun x : ℤ => P.eval x = c)).card ≤ P.natDegree := by
  have hne : P - C c ≠ 0 := by
    intro h
    have h1 : (P - C c).natDegree = 0 := by rw [h, natDegree_zero]
    rw [natDegree_sub_C] at h1
    omega
  have hsub : Multiset.Subset (A.filter (fun x : ℤ => P.eval x = c)).val (P - C c).roots := by
    intro x hx
    have hx' : x ∈ A.filter (fun x : ℤ => P.eval x = c) := Finset.mem_coe.mp hx
    rw [Polynomial.mem_roots hne]
    simp only [Polynomial.IsRoot, eval_sub, eval_C]
    have := (Finset.mem_filter.mp hx').2
    linarith
  have h1 := Polynomial.card_le_degree_of_subset_roots (p := P - C c) hsub
  rw [natDegree_sub_C] at h1
  exact h1

lemma rel_card_le_Z (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree) (A : Finset ℤ) :
    ((A.product A).filter (fun p : ℤ × ℤ => P.eval p.1 = P.eval p.2)).card ≤
      P.natDegree * A.card := by
  classical
  have hmain := card_le_fiber_mul ((A.product A).filter
      (fun p : ℤ × ℤ => P.eval p.1 = P.eval p.2)) Prod.fst A P.natDegree
    (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun a => by
      refine Finset.card_le_card_of_injOn
        (s := ((A.product A).filter
          (fun p : ℤ × ℤ => P.eval p.1 = P.eval p.2)).filter (fun p : ℤ × ℤ => p.1 = a))
        (t := A.filter (fun b : ℤ => P.eval b = P.eval a)) Prod.snd ?_ ?_ |>.trans
        (fiber_card_le_Z P hd A (P.eval a))
      · intro p hp
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        have h1' := Finset.mem_filter.mp h1.1
        have h2 := Finset.mem_product.mp h1'.1
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨h2.2, ?_⟩
        rw [← h1'.2, h1.2]
      · intro p hp q hq h
        have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
        have hq1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
        exact Prod.ext (hp1.trans hq1.symm) h)
  rw [Nat.mul_comm] at hmain
  exact hmain

lemma diff_card_le_Z (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (A : Finset ℤ) (T : ℤ) (hT : T ≠ 0) :
    ((A.product A).filter (fun p : ℤ × ℤ => P.eval p.1 - P.eval p.2 = T)).card ≤
      P.natDegree * (2 * (T.natAbs).divisors.card) := by
  classical
  have hshift : ∀ δ : ℤ, δ ≠ 0 →
      ((A.product A).filter (fun p : ℤ × ℤ =>
        P.eval p.1 - P.eval p.2 = T ∧ p.1 - p.2 = δ)).card ≤ P.natDegree := by
    intro δ hδ
    have h1 : ((A.product A).filter (fun p : ℤ × ℤ =>
        P.eval p.1 - P.eval p.2 = T ∧ p.1 - p.2 = δ)).card ≤
        (A.filter (fun x : ℤ => P.eval (x + δ) - P.eval x = T)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        have h2 := Finset.mem_product.mp h1.1
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨h2.2, ?_⟩
        have hd : p.1 = p.2 + δ := by linear_combination h1.2.2
        rw [← hd]
        exact h1.2.1
      · intro p hp q hq h
        have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.2
        have hq1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.2
        have hp1' : p.1 = p.2 + δ := by linear_combination hp1
        have hq1' : q.1 = q.2 + δ := by linear_combination hq1
        have hpn : p.1 = q.1 := by rw [hp1', hq1', h]
        exact Prod.ext hpn h
    exact h1.trans (card_shift_le_Z P δ T hδ hd A)
  let D : Finset ℤ := (T.natAbs).divisors.image (fun d : ℕ => (d : ℤ)) ∪
    (T.natAbs).divisors.image (fun d : ℕ => -(d : ℤ))
  have hDcard : D.card ≤ 2 * (T.natAbs).divisors.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ((T.natAbs).divisors.image (fun d : ℕ => (d : ℤ))).card ≤ (T.natAbs).divisors.card :=
      Finset.card_image_le
    have h2 : ((T.natAbs).divisors.image (fun d : ℕ => -(d : ℤ))).card ≤ (T.natAbs).divisors.card :=
      Finset.card_image_le
    omega
  have hmain := card_le_fiber_mul
    ((A.product A).filter (fun p : ℤ × ℤ => P.eval p.1 - P.eval p.2 = T))
    (fun p : ℤ × ℤ => p.1 - p.2) D P.natDegree
    (fun p hp => by
      have h1 := Finset.mem_filter.mp hp
      have hdvd : (p.1 - p.2) ∣ T := by
        have h := Polynomial.sub_dvd_eval_sub p.1 p.2 P
        rwa [h1.2] at h
      have hne : p.1 - p.2 ≠ 0 := by
        intro h0
        apply hT
        rw [← h1.2, sub_eq_zero.mp h0, sub_self]
      rcases lt_trichotomy (p.1 - p.2) 0 with hlt | heq | hgt
      · rw [Finset.mem_union]
        right
        rw [Finset.mem_image]
        refine ⟨(-(p.1 - p.2)).natAbs, ?_, ?_⟩
        · rw [Nat.mem_divisors]
          exact ⟨Int.natAbs_dvd_natAbs.mpr (neg_dvd.mpr hdvd), Int.natAbs_ne_zero.mpr hT⟩
        · rw [Int.natAbs_of_nonneg (by omega)]
          ring
      · exact absurd heq hne
      · rw [Finset.mem_union]
        left
        rw [Finset.mem_image]
        refine ⟨(p.1 - p.2).natAbs, ?_, ?_⟩
        · rw [Nat.mem_divisors]
          exact ⟨Int.natAbs_dvd_natAbs.mpr hdvd, Int.natAbs_ne_zero.mpr hT⟩
        · rw [Int.natAbs_of_nonneg (le_of_lt hgt)])
    (fun δ => by
      by_cases hδ : δ = 0
      · subst hδ
        have hemp : ((A.product A).filter (fun p : ℤ × ℤ =>
            P.eval p.1 - P.eval p.2 = T)).filter
            (fun p : ℤ × ℤ => p.1 - p.2 = 0) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr ?_
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
          rcases Finset.mem_filter.mp hp1 with ⟨-, hp3⟩
          have h3 : p.1 = p.2 := sub_eq_zero.mp hp2
          rw [h3, sub_self] at hp3
          exact hT hp3.symm
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      · have h1 : ((A.product A).filter (fun p : ℤ × ℤ => P.eval p.1 - P.eval p.2 = T)).filter
            (fun p : ℤ × ℤ => p.1 - p.2 = δ) =
          (A.product A).filter (fun p : ℤ × ℤ =>
            P.eval p.1 - P.eval p.2 = T ∧ p.1 - p.2 = δ) := by
          ext p
          simp only [Finset.mem_filter, and_assoc]
        rw [h1]
        exact hshift δ hδ)
  refine hmain.trans ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left P.natDegree hDcard

lemma sum_comp_eq_sum_fiber {α β M : Type*} [DecidableEq β] [Semiring M]
    (s : Finset α) (t : Finset β) (g : α → β) (f : β → M) (h : ∀ x ∈ s, g x ∈ t) :
    (∑ x ∈ s, f (g x)) = ∑ y ∈ t, ((s.filter (fun x => g x = y)).card : M) * f y := by
  have hfw : (∑ y ∈ t, ∑ x ∈ s with g x = y, f (g x)) = ∑ x ∈ s, f (g x) :=
    Finset.sum_fiberwise_of_maps_to h (fun x => f (g x))
  rw [← hfw]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have h1 : (∑ x ∈ s with g x = y, f (g x)) = ∑ x ∈ s with g x = y, f y :=
    Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
  rw [h1, Finset.sum_const, nsmul_eq_mul]

lemma ddP_eq_of_natDegree_eq_three (P : Polynomial ℤ) (hP : P.natDegree = 3) (h l x : ℤ) :
    ddP P h l x = h * l * (6 * P.coeff 3 * x + 3 * P.coeff 3 * (h + l) + 2 * P.coeff 2) := by
  have heval : ∀ t : ℤ, P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 + P.coeff 3 * t ^ 3 := by
    intro t
    rw [Polynomial.eval_eq_sum_range, hP]
    simp [Finset.sum_range_succ]
  dsimp [ddP]
  rw [heval, heval, heval, heval]
  ring

/-! ### Stage 5: counting bounds for the second difference. -/

def KZ (P : Polynomial ℤ) : ℕ :=
  (P.coeff 0).natAbs + (P.coeff 1).natAbs + (P.coeff 2).natAbs + (P.coeff 3).natAbs

lemma eval_natAbs_le (P : Polynomial ℤ) (hP : P.natDegree = 3) {N : ℕ} (hN : 1 ≤ N) {t : ℤ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ (N : ℤ)) :
    (P.eval t).natAbs ≤ KZ P * N ^ 3 := by
  have heval : P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 + P.coeff 3 * t ^ 3 := by
    rw [Polynomial.eval_eq_sum_range, hP]
    simp [Finset.sum_range_succ]
  have h1 : (P.eval t).natAbs ≤ (P.coeff 0).natAbs + (P.coeff 1 * t).natAbs +
      (P.coeff 2 * t ^ 2).natAbs + (P.coeff 3 * t ^ 3).natAbs := by
    rw [heval]
    have a1 := Int.natAbs_add_le (P.coeff 0) (P.coeff 1 * t + P.coeff 2 * t ^ 2 + P.coeff 3 * t ^ 3)
    have a2 := Int.natAbs_add_le (P.coeff 1 * t) (P.coeff 2 * t ^ 2 + P.coeff 3 * t ^ 3)
    have a3 := Int.natAbs_add_le (P.coeff 2 * t ^ 2) (P.coeff 3 * t ^ 3)
    omega
  have ht : t.natAbs ≤ N := by
    have hpos : 0 ≤ t := by omega
    have hna : ((t.natAbs : ℕ) : ℤ) = t := Int.natAbs_of_nonneg hpos
    have hle : ((t.natAbs : ℕ) : ℤ) ≤ (N : ℤ) := by omega
    exact_mod_cast hle
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
  have hp2 : (t ^ 2).natAbs = t.natAbs ^ 2 := by rw [Int.natAbs_pow]
  have hp3 : (t ^ 3).natAbs = t.natAbs ^ 3 := by rw [Int.natAbs_pow]
  rw [hp2, hp3] at h1
  have hN3 : N ≤ N ^ 3 := Nat.le_pow (by decide : 0 < 3)
  have h1N : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N (by omega)
  have ha : t.natAbs ≤ N ^ 3 := ht.trans hN3
  have hb : t.natAbs ^ 2 ≤ N ^ 3 :=
    (Nat.pow_le_pow_left ht 2).trans (Nat.pow_le_pow_right hN (by decide))
  have hc : t.natAbs ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left ht 3
  have h0 : (P.coeff 0).natAbs ≤ (P.coeff 0).natAbs * N ^ 3 := by
    simpa using Nat.mul_le_mul_left (P.coeff 0).natAbs h1N
  have h1' : (P.coeff 1).natAbs * t.natAbs ≤ (P.coeff 1).natAbs * N ^ 3 :=
    Nat.mul_le_mul_left _ ha
  have h2' : (P.coeff 2).natAbs * t.natAbs ^ 2 ≤ (P.coeff 2).natAbs * N ^ 3 :=
    Nat.mul_le_mul_left _ hb
  have h3' : (P.coeff 3).natAbs * t.natAbs ^ 3 ≤ (P.coeff 3).natAbs * N ^ 3 :=
    Nat.mul_le_mul_left _ hc
  dsimp [KZ]
  nlinarith

lemma coeff_three_ne_zero (P : Polynomial ℤ) (hP : P.natDegree = 3) : P.coeff 3 ≠ 0 := by
  have h1 : P.coeff 3 = P.leadingCoeff := by
    rw [← hP]
    exact Polynomial.coeff_natDegree
  have hne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hP
    omega
  rw [h1]
  exact Polynomial.leadingCoeff_ne_zero.mpr hne

def rho (P : Polynomial ℤ) (A : Finset ℤ) (v : ℤ) : ℕ :=
  ((A.product A).filter (fun p : ℤ × ℤ => P.eval p.1 - P.eval p.2 = v)).card

lemma rho_zero_le (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) :
    rho P A 0 ≤ 3 * A.card := by
  have h1 : rho P A 0 = ((A.product A).filter (fun p : ℤ × ℤ => P.eval p.1 = P.eval p.2)).card := by
    unfold rho
    congr 1
    exact Finset.filter_congr (fun (p : ℤ × ℤ) _ =>
      ⟨fun h => by linarith [h], fun h => by linarith [h]⟩)
  rw [h1]
  have h2 := rel_card_le_Z P (by omega) A
  rw [hP] at h2
  exact h2

lemma rho_le_of_ne_zero (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ)
    {v : ℤ} (hv : v ≠ 0) :
    rho P A v ≤ 3 * (2 * (v.natAbs).divisors.card) := by
  have h1 := diff_card_le_Z P (by omega : 2 ≤ P.natDegree) A v hv
  rw [hP] at h1
  exact h1

lemma eval_sub_natAbs_le (P : Polynomial ℤ) (hP : P.natDegree = 3) {N : ℕ} (hN : 1 ≤ N)
    {a b : ℤ} (ha1 : 1 ≤ a) (ha2 : a ≤ (N : ℤ)) (hb1 : 1 ≤ b) (hb2 : b ≤ (N : ℤ)) :
    (P.eval a - P.eval b).natAbs ≤ 2 * KZ P * N ^ 3 := by
  have h1 := eval_natAbs_le P hP hN ha1 ha2
  have h2 := eval_natAbs_le P hP hN hb1 hb2
  have h3 := Int.natAbs_sub_le (P.eval a) (P.eval b)
  linarith

/-- `rfun P A 0` as a sum of `rho` over the first pair. -/
lemma sum_rfun_eq (P : Polynomial ℤ) (A : Finset ℤ) (V : ℤ)
    (hV : ∀ z ∈ (A.product A).product (A.product A),
      ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs ≤ V) :
    (∑ w ∈ Finset.Icc (-V) V, (rfun P A w : ℝ)) = ((A.product A).card : ℝ) ^ 2 := by
  classical
  set B := A.product A
  have hV' : ∀ z ∈ B.product B, ((P.eval z.1.1 - P.eval z.1.2) +
      (P.eval z.2.1 - P.eval z.2.2)) ∈ Finset.Icc (-V) V := by
    intro z hz
    have h1 := hV z hz
    rw [Finset.mem_Icc]
    omega
  have h := sum_comp_eq_sum_fiber (B.product B) (Finset.Icc (-V) V)
    (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
      (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2))
    (fun _ => (1 : ℝ)) hV'
  have hL : (∑ z ∈ B.product B, (1 : ℝ)) = ((B.product B).card : ℝ) := by simp
  have hR : (∑ y ∈ Finset.Icc (-V) V,
      (((B.product B).filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = y)).card : ℝ) * (1 : ℝ)) =
      ∑ y ∈ Finset.Icc (-V) V, (rfun P A y : ℝ) := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hcard : ((B.product B).filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = y)).card = rfun P A y := rfl
    rw [hcard, mul_one]
  rw [hL, hR] at h
  rw [← h]
  have hcard : ((B.product B).card : ℝ) = ((B.card : ℝ)) ^ 2 := by
    have hc := Finset.card_product B B
    calc ((B.product B).card : ℝ) = ((B.card * B.card : ℕ) : ℝ) := by
          rw [show (B.product B).card = B.card * B.card from hc]
      _ = ((B.card : ℝ)) ^ 2 := by push_cast; ring
  rw [hcard]

lemma tau_sq_le {ε' : ℝ} (hε' : 0 < ε') {C₀ : ℝ}
    (hC₀ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ ε')
    {n : ℕ} (hn : 0 < n) {V : ℝ} (hV : 0 ≤ V) (hnV : (n : ℝ) ≤ V) :
    ((n.divisors.card : ℝ)) ^ 2 ≤ C₀ ^ 2 * V ^ (2 * ε') := by
  have h1 := hC₀ n hn
  have h2 : (n : ℝ) ^ ε' ≤ V ^ ε' := Real.rpow_le_rpow (by positivity) hnV (by positivity)
  have h3 : 0 ≤ (n : ℝ) ^ ε' := Real.rpow_nonneg (by positivity) _
  have h4 : ((n : ℝ) ^ ε') ^ 2 ≤ (V ^ ε') ^ 2 := by nlinarith
  calc ((n.divisors.card : ℝ)) ^ 2 ≤ (C₀ * (n : ℝ) ^ ε') ^ 2 := by nlinarith
    _ = C₀ ^ 2 * ((n : ℝ) ^ ε') ^ 2 := by ring
    _ ≤ C₀ ^ 2 * (V ^ ε') ^ 2 := by nlinarith
    _ = C₀ ^ 2 * V ^ (2 * ε') := by
        have h6 : (V ^ ε') ^ (2 : ℕ) = V ^ (ε' * ((2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast]
          exact (Real.rpow_mul hV ε' ((2 : ℕ) : ℝ)).symm
        rw [h6]
        congr 1
        congr 1
        push_cast
        ring

lemma rpow_rpow_mul (x : ℝ) (hx : 0 ≤ x) (a b : ℝ) : (x ^ a) ^ b = x ^ (a * b) :=
  (Real.rpow_mul hx a b).symm

/-! ### Divisor bound (from scratch/tau_full.lean). -/

open Filter
open scoped Topology

lemma log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.log x ^ k ≤ C * x ^ ε := by
  have h1 : Tendsto (fun y : ℝ => Real.log y ^ k / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log (x ^ ε) ^ k / x ^ ε) atTop (𝓝 0) :=
    h1.comp (tendsto_rpow_atTop hε)
  have h3 : Tendsto (fun x : ℝ => (ε ^ k)⁻¹ * (Real.log (x ^ ε) ^ k / x ^ ε)) atTop (𝓝 0) := by
    simpa using h2.const_mul ((ε ^ k)⁻¹)
  have h4 : Tendsto (fun x : ℝ => Real.log x ^ k / x ^ ε) atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx, mul_pow]
    have hεk : (ε : ℝ) ^ k ≠ 0 := pow_ne_zero k hε.ne'
    have hxp : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx ε).ne'
    field_simp [hεk, hxp]
  have h5 : ∀ᶠ x : ℝ in atTop, Real.log x ^ k / x ^ ε ≤ 1 :=
    h4.eventually_le_const one_pos
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h5
  refine ⟨max 1 (Real.log (max X₀ 1) ^ k), by positivity, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  by_cases h : X₀ ≤ x
  · have hx1 := hX₀ x h
    have hpow : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
    have hthis := (div_le_one hpow).mp hx1
    calc Real.log x ^ k ≤ x ^ ε := hthis
      _ ≤ max 1 (Real.log (max X₀ 1) ^ k) * x ^ ε := by
          have hle : 1 ≤ max 1 (Real.log (max X₀ 1) ^ k) := le_max_left _ _
          nlinarith [hpow]
  · have hlt : x < X₀ := not_le.mp h
    have hlog : Real.log x ≤ Real.log (max X₀ 1) := by
      refine Real.log_le_log hxpos (le_trans (le_of_lt hlt) (le_max_left _ _))
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
    have hp : Real.log x ^ k ≤ Real.log (max X₀ 1) ^ k :=
      pow_le_pow_left₀ hlog0 hlog k
    have hC : Real.log (max X₀ 1) ^ k ≤ max 1 (Real.log (max X₀ 1) ^ k) := le_max_right _ _
    have hpow : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
    calc Real.log x ^ k ≤ Real.log (max X₀ 1) ^ k := hp
      _ ≤ max 1 (Real.log (max X₀ 1) ^ k) := hC
      _ ≤ max 1 (Real.log (max X₀ 1) ^ k) * x ^ ε := by
          have hle : 1 ≤ max 1 (Real.log (max X₀ 1) ^ k) := le_max_left _ _
          nlinarith [hpow]

lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h : ∀ i ∈ s, f i ≤ g i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha' : f a ≤ g a := h a (Finset.mem_insert_self a s)
    have hfs : (0 : ℝ) ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hgs : (0 : ℝ) ≤ ∏ i ∈ s, g i :=
      Finset.prod_nonneg (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hga : (0 : ℝ) ≤ g a := hg a (Finset.mem_insert_self a s)
    have ih' : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha' ih' hfs hga

lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i ^ r) = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : (0 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : (0 : ℝ) ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow ha0 hs0,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

open Nat Finset in
theorem divisors_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  let y : ℝ := 2 ^ (1 / (ε / 2))
  let K : ℕ := ⌈y⌉₊
  obtain ⟨C₀, hC₀, hlog⟩ := log_pow_le_rpow K hε₂
  let c₁ : ℝ := max C₀ 1
  have hc₁ : 0 < c₁ := by positivity
  let c₂ : ℝ := ((1 / Real.log 2 + 1) * 2) ^ K * 2 ^ (ε / 2)
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
  intro n hn
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let S : Finset ℕ := n.primeFactors
  let small : ℕ → Prop := fun p => (p : ℝ) ≤ y
  have hcast : (n.divisors.card : ℝ) = ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0]
    push_cast
    rfl
  have hsplit : (∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ)) =
      (∏ p ∈ S.filter small, ((n.factorization p + 1 : ℕ) : ℝ)) *
      (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ)) :=
    (Finset.prod_filter_mul_prod_filter_not S small
      (fun p => ((n.factorization p + 1 : ℕ) : ℝ))).symm
  -- the small-prime part, bounded in ℕ and then cast
  have hfac_nat : ∀ p ∈ S.filter small,
      n.factorization p + 1 ≤ Nat.log 2 n + 1 := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn hdvd
    have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
      Nat.pow_le_pow_left hprime.two_le _
    have hlogp : n.factorization p ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) (h2.trans hle)
    exact Nat.add_le_add_right hlogp 1
  have hcards : (S.filter small).card ≤ K := by
    have hsub : S.filter small ⊆ Finset.Icc 1 K := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hple : (p : ℝ) ≤ y := (Finset.mem_filter.mp hp).2
      have hpK : p ≤ K := by
        have h1 : (p : ℝ) ≤ (K : ℝ) := hple.trans (Nat.le_ceil y)
        exact_mod_cast h1
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors hpS, hpK⟩
    calc (S.filter small).card ≤ (Finset.Icc 1 K).card := Finset.card_le_card hsub
      _ = K := by simp
  have hsmall_nat : (∏ p ∈ S.filter small, (n.factorization p + 1)) ≤
      (Nat.log 2 n + 1) ^ K := by
    calc (∏ p ∈ S.filter small, (n.factorization p + 1))
        ≤ ∏ _p ∈ S.filter small, (Nat.log 2 n + 1) := Finset.prod_le_prod hfac_nat
      _ = (Nat.log 2 n + 1) ^ (S.filter small).card := Finset.prod_const _
      _ ≤ (Nat.log 2 n + 1) ^ K :=
          pow_le_pow_right₀ (Nat.succ_le_succ (Nat.zero_le _)) hcards
  have hsmall : (∏ p ∈ S.filter small, ((n.factorization p + 1 : ℕ) : ℝ)) ≤
      ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ K := by
    rw [← Nat.cast_prod]
    exact_mod_cast hsmall_nat
  -- the binary logarithm bounded by the real one
  have hBbound : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 + 1 := by
    have hpow : 2 ^ Nat.log 2 n ≤ n + 1 := Nat.pow_log_le_add_one 2 n
    have hlog1 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log ((n : ℝ) + 1) := by
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast hpow
    rw [Real.log_pow] at hlog1
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hk : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    have hcast1 : ((Nat.log 2 n + 1 : ℕ) : ℝ) = ((Nat.log 2 n : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith
  have hL0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLp : (Real.log ((n : ℝ) + 1) + 1) ^ K ≤ 2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by
    have hlog1 : Real.log ((n : ℝ) + 1) ^ K ≤ C₀ * ((n : ℝ) + 1) ^ (ε / 2) :=
      hlog ((n : ℝ) + 1) (by linarith)
    have hp1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (ε / 2) :=
      Real.one_le_rpow (by linarith) (le_of_lt hε₂)
    have hc1 : C₀ ≤ c₁ := le_max_left _ _
    have h1c : (1 : ℝ) ≤ c₁ := le_max_right _ _
    have h2K : (0 : ℝ) ≤ 2 ^ K := by positivity
    rcases le_or_gt (Real.log ((n : ℝ) + 1)) 1 with hL | hL
    · have hx : Real.log ((n : ℝ) + 1) + 1 ≤ 2 := by linarith
      calc (Real.log ((n : ℝ) + 1) + 1) ^ K ≤ 2 ^ K := pow_le_pow_left₀ (by positivity) hx K
        _ ≤ 2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by
            have hs1 : 2 ^ K * 1 ≤ 2 ^ K * c₁ := mul_le_mul_of_nonneg_left h1c h2K
            have hs2 : 2 ^ K * c₁ * 1 ≤ 2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) :=
              mul_le_mul_of_nonneg_left hp1 (by positivity)
            linarith
    · have hx : Real.log ((n : ℝ) + 1) + 1 ≤ 2 * Real.log ((n : ℝ) + 1) := by linarith
      calc (Real.log ((n : ℝ) + 1) + 1) ^ K ≤ (2 * Real.log ((n : ℝ) + 1)) ^ K :=
            pow_le_pow_left₀ (by positivity) hx K
        _ = 2 ^ K * Real.log ((n : ℝ) + 1) ^ K := by rw [mul_pow]
        _ ≤ 2 ^ K * (C₀ * ((n : ℝ) + 1) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hlog1 h2K
        _ ≤ 2 ^ K * (c₁ * ((n : ℝ) + 1) ^ (ε / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ h2K
            exact mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = 2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by ring
  have hsmall' : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ K ≤
      ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by
    have hbase : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
        (1 / Real.log 2 + 1) * (Real.log ((n : ℝ) + 1) + 1) := by
      have hpos : 0 ≤ 1 / Real.log 2 := by positivity
      have hs1 : Real.log ((n : ℝ) + 1) / Real.log 2 ≤
          (1 / Real.log 2) * (Real.log ((n : ℝ) + 1) + 1) := by
        have hstep : (1 / Real.log 2) * Real.log ((n : ℝ) + 1) ≤
            (1 / Real.log 2) * (Real.log ((n : ℝ) + 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
        have heq : Real.log ((n : ℝ) + 1) / Real.log 2 =
            (1 / Real.log 2) * Real.log ((n : ℝ) + 1) := by ring
        linarith
      have hs2 : (1 : ℝ) ≤ (1 / Real.log 2 + 1) * (Real.log ((n : ℝ) + 1) + 1) := by
        have hstep : 1 * 1 ≤ (1 / Real.log 2 + 1) * (Real.log ((n : ℝ) + 1) + 1) :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
        linarith
      linarith [hBbound]
    calc ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ K ≤
          ((1 / Real.log 2 + 1) * (Real.log ((n : ℝ) + 1) + 1)) ^ K :=
          pow_le_pow_left₀ (by positivity) hbase K
      _ = (1 / Real.log 2 + 1) ^ K * (Real.log ((n : ℝ) + 1) + 1) ^ K := by rw [mul_pow]
      _ ≤ (1 / Real.log 2 + 1) ^ K * (2 ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hLp (by positivity)
      _ = ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) := by
          rw [mul_pow]; ring
  -- the large-prime part
  have hfac : ∀ p ∈ S.filter (fun p => ¬ small p),
      ((n.factorization p + 1 : ℕ) : ℝ) ≤ ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpy : y < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) < (p : ℝ) ^ (ε / 2) := by
      have hy : y ^ (ε / 2) = 2 := by
        dsimp [y]
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity : (ε / 2) ≠ 0),
          Real.rpow_one]
      calc (2 : ℝ) = y ^ (ε / 2) := hy.symm
        _ < (p : ℝ) ^ (ε / 2) := Real.rpow_lt_rpow (by positivity) hpy (by positivity)
    have h1 : ((n.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n.factorization p := by
      exact_mod_cast (Nat.lt_two_pow_self : n.factorization p < 2 ^ n.factorization p)
    have h2 : (2 : ℝ) ^ n.factorization p ≤ ((p : ℝ) ^ (ε / 2)) ^ n.factorization p :=
      pow_le_pow_left₀ (by positivity) hp2.le _
    have h3 : ((p : ℝ) ^ (ε / 2)) ^ n.factorization p =
        ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpS
        exact_mod_cast hpr.pos.le
      calc ((p : ℝ) ^ (ε / 2)) ^ n.factorization p
          = ((p : ℝ) ^ (ε / 2)) ^ ((n.factorization p : ℕ) : ℝ) := by
            rw [← Real.rpow_natCast]
        _ = (p : ℝ) ^ ((ε / 2) * ((n.factorization p : ℕ) : ℝ)) :=
            (Real.rpow_mul hp0 _ _).symm
        _ = (p : ℝ) ^ (((n.factorization p : ℕ) : ℝ) * (ε / 2)) := by congr 1; ring
        _ = ((p : ℝ) ^ ((n.factorization p : ℕ) : ℝ)) ^ (ε / 2) := Real.rpow_mul hp0 _ _
        _ = ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := by rw [Real.rpow_natCast]
    linarith
  have hlarge : (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ)) ≤
      (n : ℝ) ^ (ε / 2) := by
    have hstep1 : (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ)) ≤
        ∏ p ∈ S.filter (fun p => ¬ small p), ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) :=
      real_prod_le_prod hfac
        (fun p hp => by exact_mod_cast Nat.zero_le (n.factorization p + 1))
        (fun p hp => by positivity)
    have hprod : (∏ p ∈ S.filter (fun p => ¬ small p),
        ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2)) =
        (∏ p ∈ S.filter (fun p => ¬ small p), (p : ℝ) ^ (n.factorization p)) ^ (ε / 2) :=
      real_prod_rpow _ _ _ (fun p hp => by positivity)
    have hnat : (∏ p ∈ S, p ^ (n.factorization p)) = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k)]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hnat_le : (∏ p ∈ S.filter (fun p => ¬ small p), p ^ (n.factorization p)) ≤ n := by
      calc (∏ p ∈ S.filter (fun p => ¬ small p), p ^ (n.factorization p))
          ≤ ∏ p ∈ S, p ^ (n.factorization p) :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
              (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
        _ = n := hnat
    have hle : (∏ p ∈ S.filter (fun p => ¬ small p), (p : ℝ) ^ (n.factorization p)) ≤ (n : ℝ) := by
      simp_rw [← Nat.cast_pow]
      rw [← Nat.cast_prod]
      exact_mod_cast hnat_le
    calc (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ ∏ p ∈ S.filter (fun p => ¬ small p), ((p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := hstep1
      _ = (∏ p ∈ S.filter (fun p => ¬ small p), (p : ℝ) ^ (n.factorization p)) ^ (ε / 2) := hprod
      _ ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hle (le_of_lt hε₂)
  -- combine
  have hshift : ((n : ℝ) + 1) ^ (ε / 2) ≤ 2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    calc ((n : ℝ) + 1) ^ (ε / 2) ≤ (2 * (n : ℝ)) ^ (ε / 2) :=
          Real.rpow_le_rpow (by linarith) h2n (le_of_lt hε₂)
      _ = 2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := Real.mul_rpow (by positivity) (by positivity)
  have hfin : (n.divisors.card : ℝ) ≤ c₁ * c₂ * (n : ℝ) ^ ε := by
    calc (n.divisors.card : ℝ) = ∏ p ∈ S, ((n.factorization p + 1 : ℕ) : ℝ) := hcast
      _ = (∏ p ∈ S.filter small, ((n.factorization p + 1 : ℕ) : ℝ)) *
          (∏ p ∈ S.filter (fun p => ¬ small p), ((n.factorization p + 1 : ℕ) : ℝ)) := hsplit
      _ ≤ ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
          mul_le_mul (hsmall.trans hsmall') hlarge (by positivity) (by positivity)
      _ ≤ ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * (2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) *
          (n : ℝ) ^ (ε / 2) := by
          have hpos : (0 : ℝ) ≤ ((1 / Real.log 2 + 1) * 2) ^ K * c₁ := by positivity
          have hmul : ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * ((n : ℝ) + 1) ^ (ε / 2) ≤
              ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * (2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hshift hpos
          have hrhs : (0 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by positivity
          exact mul_le_mul_of_nonneg_right hmul hrhs
      _ = c₁ * c₂ * (n : ℝ) ^ ε := by
          dsimp [c₂]
          have hrw : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
            rw [← Real.rpow_add hnR]
            congr 1
            ring
          calc ((1 / Real.log 2 + 1) * 2) ^ K * c₁ * (2 ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) *
                (n : ℝ) ^ (ε / 2)
              = c₁ * (((1 / Real.log 2 + 1) * 2) ^ K * 2 ^ (ε / 2)) *
                ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
            _ = c₁ * (((1 / Real.log 2 + 1) * 2) ^ K * 2 ^ (ε / 2)) * (n : ℝ) ^ ε := by rw [hrw]
  exact hfin

/-! ### Stage 8: the Hua bound for cubic polynomials on the full interval. -/


/-! ### Hughes–Wooley linear-slice lemma for cubics (survey Appendix A, B1/B2).

For `P` of degree three and an arbitrary finite `A ⊆ ℤ`, the number of quadruples
`(x₁,x₂,y₁,y₂) ∈ A⁴` with `P x₁ + P x₂ − P y₁ − P y₂ = l` *and* `x₁ − y₁ + x₂ = y₂` is
`≤ 3 |A|²` for `l = 0` and `≤ 8 τ₃(|l|)` otherwise. -/

/-- The linear defect of a quadruple `((x₁,y₁),(x₂,y₂))`. -/
def ldiff (z : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ := z.1.1 - z.1.2 + z.2.1 - z.2.2

/-- The cubic collision count on the linear slice `x₁ − y₁ + x₂ = y₂`. -/
def c2 (P : Polynomial ℤ) (A : Finset ℤ) (l : ℤ) : ℕ :=
  (((A.product A).product (A.product A)).filter
    (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
      (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = l ∧ ldiff z = 0)).card

lemma eval_cubic (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hP]
  have h4 : P.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp [h4]
  ring

/-- Lemma B1: on the linear slice the cubic difference factors. -/
lemma hua_factor (P : Polynomial ℤ) (hP : P.natDegree = 3) (z : (ℤ × ℤ) × (ℤ × ℤ))
    (hz : ldiff z = 0) :
    (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) =
      (z.1.1 - z.1.2) * (z.2.1 - z.1.2) *
        (-(3 * P.coeff 3 * (z.1.2 + z.2.2) + 2 * P.coeff 2)) := by
  have hy : z.2.2 = z.1.1 - z.1.2 + z.2.1 := by dsimp [ldiff] at hz; omega
  rw [eval_cubic P hP, eval_cubic P hP, eval_cubic P hP, eval_cubic P hP, hy]
  ring

/-- The ordered three-fold divisor function. -/
def tau3 (n : ℕ) : ℕ :=
  ((((Finset.Icc 1 n).product (Finset.Icc 1 n)).product (Finset.Icc 1 n)).filter
    (fun t : (ℕ × ℕ) × ℕ => t.1.1 * t.1.2 * t.2 = n)).card

lemma tau3_le_sq (n : ℕ) : tau3 n ≤ (n.divisors.card) ^ 2 := by
  classical
  set D := ((Finset.Icc 1 n).product (Finset.Icc 1 n)).product (Finset.Icc 1 n)
  have h1 : (D.filter (fun t : (ℕ × ℕ) × ℕ => t.1.1 * t.1.2 * t.2 = n)).card ≤
      (n.divisors.product n.divisors).card := by
    refine Finset.card_le_card_of_injOn
      (s := D.filter (fun t : (ℕ × ℕ) × ℕ => t.1.1 * t.1.2 * t.2 = n))
      (t := n.divisors.product n.divisors) (fun t => (t.1.1, t.1.2)) ?_ ?_
    · intro t ht
      have hmem := Finset.mem_filter.mp ht
      have hmem' := Finset.mem_product.mp hmem.1
      have h1' := Finset.mem_product.mp hmem'.1
      have h2' := Finset.mem_Icc.mp h1'.1
      have h3' := Finset.mem_Icc.mp h1'.2
      have h4' := Finset.mem_Icc.mp hmem'.2
      have hn : n ≠ 0 := by
        intro h0
        rw [h0] at hmem
        have hpos : 0 < t.1.1 * t.1.2 * t.2 := by nlinarith [h2'.1, h3'.1, h4'.1]
        omega
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [Nat.mem_divisors]
        refine ⟨⟨t.1.2 * t.2, by linarith [hmem.2]⟩, hn⟩
      · rw [Nat.mem_divisors]
        refine ⟨⟨t.1.1 * t.2, by linarith [hmem.2]⟩, hn⟩
    · intro t ht t' ht' heq
      have hmem := Finset.mem_filter.mp ht
      have hmem' := Finset.mem_filter.mp ht'
      have hD := Finset.mem_product.mp hmem.1
      have hD1 := Finset.mem_product.mp hD.1
      have ha := (Finset.mem_Icc.mp hD1.1).1
      have hb := (Finset.mem_Icc.mp hD1.2).1
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨h11, h12⟩
      have h3 : t.2 = t'.2 := by
        have h1 : t.1.1 * t.1.2 * t.2 = t.1.1 * t.1.2 * t'.2 := by
          calc t.1.1 * t.1.2 * t.2 = n := hmem.2
            _ = t'.1.1 * t'.1.2 * t'.2 := hmem'.2.symm
            _ = t.1.1 * t.1.2 * t'.2 := by rw [h11, h12]
        have hpos : 0 < t.1.1 * t.1.2 := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left hpos h1
      exact Prod.ext (Prod.ext h11 h12) h3
  calc tau3 n ≤ (n.divisors.product n.divisors).card := h1
    _ = n.divisors.card * n.divisors.card := Finset.card_product _ _
    _ = (n.divisors.card) ^ 2 := by ring

/-- Lemma B2, second part: on the linear slice, `l ≠ 0` gives a divisor bound. -/
lemma c2_le_tau3 (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) {l : ℤ} (hl : l ≠ 0) :
    c2 P A l ≤ 8 * tau3 l.natAbs := by
  classical
  set Q := (A.product A).product (A.product A)
  set S := Q.filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
    (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = l ∧ ldiff z = 0)
  set n := l.natAbs
  have hn0 : (n : ℤ) ≠ 0 := by
    intro h0
    have h1 : n = 0 := by exact_mod_cast h0
    dsimp [n] at h1
    exact Int.natAbs_ne_zero.mpr hl h1
  have hnn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
  set I : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  set B := (I.product I).product I
  set T := B.filter (fun t : (ℤ × ℤ) × ℤ => t.1.1 * t.1.2 * t.2 = l)
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
  -- a nonzero integer factor of a product equal to `l` has absolute value at most `|l|`
  have hbound : ∀ a b c : ℤ, a * b * c = l → a ∈ I ∧ b ∈ I ∧ c ∈ I := by
    intro a b c hprod
    have hne : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
      refine ⟨?_, ?_, ?_⟩
      · intro h0; rw [h0] at hprod; simp at hprod; exact absurd hprod.symm hl
      · intro h0; rw [h0] at hprod; simp at hprod; exact absurd hprod.symm hl
      · intro h0; rw [h0] at hprod; simp at hprod; exact absurd hprod.symm hl
    have habs : a.natAbs * b.natAbs * c.natAbs = n := by
      have h2 : (a * b * c).natAbs = n := by rw [hprod]
      rw [Int.natAbs_mul, Int.natAbs_mul] at h2
      exact h2
    have hb1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hne.2.1
    have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hne.2.2
    have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr hne.1
    have hle : a.natAbs ≤ n := by
      calc a.natAbs = a.natAbs * 1 * 1 := by ring
        _ ≤ a.natAbs * b.natAbs * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ hb1)
        _ ≤ a.natAbs * b.natAbs * c.natAbs := Nat.mul_le_mul_left _ hc1
        _ = n := habs
    have hle' : b.natAbs ≤ n := by
      calc b.natAbs = 1 * b.natAbs * 1 := by ring
        _ ≤ a.natAbs * b.natAbs * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right _ ha1)
        _ ≤ a.natAbs * b.natAbs * c.natAbs := Nat.mul_le_mul_left _ hc1
        _ = n := habs
    have hle'' : c.natAbs ≤ n := by
      calc c.natAbs = 1 * 1 * c.natAbs := by ring
        _ ≤ a.natAbs * 1 * c.natAbs := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 1 ha1)
        _ ≤ a.natAbs * b.natAbs * c.natAbs :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hb1) (Nat.le_refl _)
        _ = n := habs
    have hA : |a| ≤ (n : ℤ) := by
      have h2 : (a.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle
      rwa [Int.natCast_natAbs] at h2
    have hB : |b| ≤ (n : ℤ) := by
      have h2 : (b.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle'
      rwa [Int.natCast_natAbs] at h2
    have hC : |c| ≤ (n : ℤ) := by
      have h2 : (c.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle''
      rwa [Int.natCast_natAbs] at h2
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]; have := abs_le.mp hA; omega
    · rw [Finset.mem_Icc]; have := abs_le.mp hB; omega
    · rw [Finset.mem_Icc]; have := abs_le.mp hC; omega
  have h1 : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (s := S) (t := T)
      (fun z => ((z.1.1 - z.1.2, z.2.1 - z.1.2),
        -(3 * P.coeff 3 * (z.1.2 + z.2.2) + 2 * P.coeff 2))) ?_ ?_
    · intro z hz
      have hmem := Finset.mem_filter.mp hz
      have hfac := hua_factor P hP z hmem.2.2
      have hprod : (z.1.1 - z.1.2) * (z.2.1 - z.1.2) *
          (-(3 * P.coeff 3 * (z.1.2 + z.2.2) + 2 * P.coeff 2)) = l := by
        rw [← hfac]; exact hmem.2.1
      refine Finset.mem_filter.mpr ⟨?_, hprod⟩
      have hb := hbound (z.1.1 - z.1.2) (z.2.1 - z.1.2)
        (-(3 * P.coeff 3 * (z.1.2 + z.2.2) + 2 * P.coeff 2)) hprod
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb.1, hb.2.1⟩, hb.2.2⟩
    · intro z hz z' hz' heq
      have hmem := Finset.mem_filter.mp hz
      have hmem' := Finset.mem_filter.mp hz'
      have heq1 : z.1.1 - z.1.2 = z'.1.1 - z'.1.2 := congrArg (fun t : (ℤ × ℤ) × ℤ => t.1.1) heq
      have heq2 : z.2.1 - z.1.2 = z'.2.1 - z'.1.2 := congrArg (fun t : (ℤ × ℤ) × ℤ => t.1.2) heq
      have heq3 : 3 * P.coeff 3 * (z.1.2 + z.2.2) = 3 * P.coeff 3 * (z'.1.2 + z'.2.2) := by
        have h := congrArg (fun t : (ℤ × ℤ) × ℤ => t.2) heq
        linarith
      have hy1 : z.2.2 = z.1.1 - z.1.2 + z.2.1 := by dsimp [ldiff] at hmem; omega
      have hy2 : z'.2.2 = z'.1.1 - z'.1.2 + z'.2.1 := by dsimp [ldiff] at hmem'; omega
      have hd : z.1.2 + z.2.2 - (z'.1.2 + z'.2.2) = 2 * (z.1.2 - z'.1.2) := by linarith
      have h6 : 3 * P.coeff 3 * (z.1.2 + z.2.2 - (z'.1.2 + z'.2.2)) = 0 := by
        linear_combination heq3
      rw [hd] at h6
      have h7 : 6 * (P.coeff 3 * (z.1.2 - z'.1.2)) = 0 := by linear_combination h6
      have h3 : P.coeff 3 * (z.1.2 - z'.1.2) = 0 := by
        have h8 : 6 * (P.coeff 3 * (z.1.2 - z'.1.2)) = 6 * 0 := by rw [h7]; ring
        exact mul_left_cancel₀ (by norm_num) h8
      have h5 : z.1.2 = z'.1.2 := by
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h ha3
        · linarith
      have hx1 : z.1.1 = z'.1.1 := by linarith
      have hx2 : z.2.1 = z'.2.1 := by linarith
      have hy : z.2.2 = z'.2.2 := by linarith
      exact Prod.ext (Prod.ext hx1 h5) (Prod.ext hx2 hy)
  have h2 : T.card ≤ 8 * tau3 n := by
    set Sg := ((Finset.Icc 0 1).product (Finset.Icc 0 1)).product (Finset.Icc 0 1)
    set D := ((Finset.Icc 1 n).product (Finset.Icc 1 n)).product (Finset.Icc 1 n)
    set D' := D.filter (fun t : (ℕ × ℕ) × ℕ => t.1.1 * t.1.2 * t.2 = n)
    have hkey : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → a.natAbs = b.natAbs →
        (if 0 < a then (1 : ℕ) else 0) = (if 0 < b then 1 else 0) → a = b := by
      intro a b ha hb hab hsg
      rcases lt_trichotomy a 0 with h | h | h
      · have ha0 : ¬ (0 < a) := by omega
        have hb' : ¬ (0 < b) := by
          intro hbb
          have hsg' : (0 : ℕ) = 1 := by simpa [ha0, hbb] using hsg
          exact absurd hsg' (by decide)
        have hb2 : b < 0 := by omega
        have h1 : a = -(a.natAbs : ℤ) := by omega
        have h2 : b = -(b.natAbs : ℤ) := by omega
        omega
      · exact absurd h ha
      · have hb' : 0 < b := by
          by_contra hbb
          have hsg' : (1 : ℕ) = 0 := by simpa [h, hbb] using hsg
          exact absurd hsg' (by decide)
        have h1 : a = (a.natAbs : ℤ) := by omega
        have h2 : b = (b.natAbs : ℤ) := by omega
        omega
    calc T.card ≤ (Sg.product D').card := by
          refine Finset.card_le_card_of_injOn (s := T) (t := Sg.product D')
            (fun t => (((if 0 < t.1.1 then (1 : ℕ) else 0, if 0 < t.1.2 then 1 else 0),
                if 0 < t.2 then 1 else 0),
              ((t.1.1.natAbs, t.1.2.natAbs), t.2.natAbs))) ?_ ?_
          · intro t ht
            have hmem := Finset.mem_filter.mp ht
            have hb := hbound t.1.1 t.1.2 t.2 hmem.2
            have hne : t.1.1 ≠ 0 ∧ t.1.2 ≠ 0 ∧ t.2 ≠ 0 := by
              refine ⟨?_, ?_, ?_⟩
              · intro h0; rw [h0] at hmem; simp at hmem; exact absurd hmem.2.symm hl
              · intro h0; rw [h0] at hmem; simp at hmem; exact absurd hmem.2.symm hl
              · intro h0; rw [h0] at hmem; simp at hmem; exact absurd hmem.2.symm hl
            have habs : t.1.1.natAbs * t.1.2.natAbs * t.2.natAbs = n := by
              have h2 : (t.1.1 * t.1.2 * t.2).natAbs = n := by rw [hmem.2]
              rw [Int.natAbs_mul, Int.natAbs_mul] at h2
              exact h2
            have hpos1 : 1 ≤ t.1.1.natAbs := Int.natAbs_pos.mpr hne.1
            have hpos2 : 1 ≤ t.1.2.natAbs := Int.natAbs_pos.mpr hne.2.1
            have hpos3 : 1 ≤ t.2.natAbs := Int.natAbs_pos.mpr hne.2.2
            refine Finset.mem_product.mpr ⟨?_, ?_⟩
            · dsimp only
              refine Finset.mem_product.mpr ⟨?_, ?_⟩
              · refine Finset.mem_product.mpr ⟨?_, ?_⟩
                · show (if 0 < t.1.1 then (1 : ℕ) else 0) ∈ Finset.Icc 0 1
                  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> (split_ifs <;> omega)
                · show (if 0 < t.1.2 then (1 : ℕ) else 0) ∈ Finset.Icc 0 1
                  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> (split_ifs <;> omega)
              · show (if 0 < t.2 then (1 : ℕ) else 0) ∈ Finset.Icc 0 1
                refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> (split_ifs <;> omega)
            · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_Icc.mpr ⟨hpos1, by
                    calc t.1.1.natAbs = t.1.1.natAbs * 1 * 1 := by ring
                      _ ≤ t.1.1.natAbs * t.1.2.natAbs * 1 :=
                        Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left _ hpos2)
                      _ ≤ t.1.1.natAbs * t.1.2.natAbs * t.2.natAbs :=
                        Nat.mul_le_mul_left _ hpos3
                      _ = n := habs⟩,
                  Finset.mem_Icc.mpr ⟨hpos2, by
                    calc t.1.2.natAbs = 1 * t.1.2.natAbs * 1 := by ring
                      _ ≤ t.1.1.natAbs * t.1.2.natAbs * 1 :=
                        Nat.mul_le_mul_right 1 (Nat.mul_le_mul_right _ hpos1)
                      _ ≤ t.1.1.natAbs * t.1.2.natAbs * t.2.natAbs :=
                        Nat.mul_le_mul_left _ hpos3
                      _ = n := habs⟩⟩,
                Finset.mem_Icc.mpr ⟨hpos3, by
                  calc t.2.natAbs = 1 * 1 * t.2.natAbs := by ring
                    _ ≤ t.1.1.natAbs * 1 * t.2.natAbs :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 1 hpos1)
                    _ ≤ t.1.1.natAbs * t.1.2.natAbs * t.2.natAbs :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left _ hpos2) (Nat.le_refl _)
                    _ = n := habs⟩⟩, habs⟩
          · intro t ht t' ht' heq
            have hmem := Finset.mem_filter.mp ht
            have hmem' := Finset.mem_filter.mp ht'
            have hne : t.1.1 ≠ 0 ∧ t.1.2 ≠ 0 ∧ t.2 ≠ 0 := by
              refine ⟨?_, ?_, ?_⟩
              · intro h0; rw [h0] at hmem; simp at hmem; exact absurd hmem.2.symm hl
              · intro h0; rw [h0] at hmem; simp at hmem; exact absurd hmem.2.symm hl
              · intro h0; rw [h0] at hmem; simp at hmem; exact absurd hmem.2.symm hl
            have hne' : t'.1.1 ≠ 0 ∧ t'.1.2 ≠ 0 ∧ t'.2 ≠ 0 := by
              refine ⟨?_, ?_, ?_⟩
              · intro h0; rw [h0] at hmem'; simp at hmem'; exact absurd hmem'.2.symm hl
              · intro h0; rw [h0] at hmem'; simp at hmem'; exact absurd hmem'.2.symm hl
              · intro h0; rw [h0] at hmem'; simp at hmem'; exact absurd hmem'.2.symm hl
            have hs1 : (if 0 < t.1.1 then (1 : ℕ) else 0) = (if 0 < t'.1.1 then 1 else 0) :=
              congrArg (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => p.1.1.1) heq
            have hs2 : (if 0 < t.1.2 then (1 : ℕ) else 0) = (if 0 < t'.1.2 then 1 else 0) :=
              congrArg (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => p.1.1.2) heq
            have hs3 : (if 0 < t.2 then (1 : ℕ) else 0) = (if 0 < t'.2 then 1 else 0) :=
              congrArg (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => p.1.2) heq
            have ha1 : t.1.1.natAbs = t'.1.1.natAbs :=
              congrArg (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => p.2.1.1) heq
            have ha2 : t.1.2.natAbs = t'.1.2.natAbs :=
              congrArg (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => p.2.1.2) heq
            have ha3' : t.2.natAbs = t'.2.natAbs :=
              congrArg (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => p.2.2) heq
            have e1 := hkey t.1.1 t'.1.1 hne.1 hne'.1 ha1 hs1
            have e2 := hkey t.1.2 t'.1.2 hne.2.1 hne'.2.1 ha2 hs2
            have e3 := hkey t.2 t'.2 hne.2.2 hne'.2.2 ha3' hs3
            exact Prod.ext (Prod.ext e1 e2) e3
      _ = Sg.card * D'.card := Finset.card_product _ _
      _ = 8 * tau3 n := by
          have hsg : Sg.card = 8 := by
            dsimp [Sg]
            rw [Finset.card_product, Finset.card_product]
            simp only [Nat.card_Icc]
          rw [hsg]
          dsimp [tau3, D', D]
  calc c2 P A l = S.card := rfl
    _ ≤ T.card := h1
    _ ≤ 8 * tau3 n := h2

/-- Lemma B2, first part: the `l = 0` slice. -/
lemma c2_zero_le (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) :
    c2 P A 0 ≤ 3 * A.card ^ 2 := by
  classical
  set Q := (A.product A).product (A.product A)
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
  set S0 := Q.filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
    (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = 0 ∧ ldiff z = 0)
  set S1 := Q.filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.1.1 = z.1.2 ∧ ldiff z = 0)
  set S2 := Q.filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.2.1 = z.1.2 ∧ ldiff z = 0)
  set S3 := Q.filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
    3 * P.coeff 3 * (z.1.2 + z.2.2) + 2 * P.coeff 2 = 0 ∧ ldiff z = 0)
  have hsub : S0 ⊆ S1 ∪ S2 ∪ S3 := by
    intro z hz
    have hmem := Finset.mem_filter.mp hz
    have hfac := hua_factor P hP z hmem.2.2
    have h0 : (z.1.1 - z.1.2) * (z.2.1 - z.1.2) *
        (-(3 * P.coeff 3 * (z.1.2 + z.2.2) + 2 * P.coeff 2)) = 0 := by
      rw [← hfac]; exact hmem.2.1
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hmem.1, by linarith, hmem.2.2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hmem.1, by linarith, hmem.2.2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, by linarith, hmem.2.2⟩)
  have hc1 : S0.card ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
  have hu : (S1 ∪ S2 ∪ S3).card ≤ S1.card + S2.card + S3.card := by
    calc (S1 ∪ S2 ∪ S3).card ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + S3.card := by
          have := Finset.card_union_le S1 S2; omega
  have h1 : S1.card ≤ (A.product A).card := by
    refine Finset.card_le_card_of_injOn (s := S1) (t := A.product A)
      (fun z => (z.1.1, z.2.1)) ?_ ?_
    · intro z hz
      have hmem := Finset.mem_filter.mp hz
      have hq := Finset.mem_product.mp hmem.1
      have hq1 := Finset.mem_product.mp hq.1
      have hq2 := Finset.mem_product.mp hq.2
      exact Finset.mem_product.mpr ⟨hq1.1, hq2.1⟩
    · intro z hz z' hz' heq
      have hmem := Finset.mem_filter.mp hz
      have hmem' := Finset.mem_filter.mp hz'
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨e1, e2⟩
      have hy1 : z.2.2 = z.1.1 - z.1.2 + z.2.1 := by dsimp [ldiff] at hmem; omega
      have hy2 : z'.2.2 = z'.1.1 - z'.1.2 + z'.2.1 := by dsimp [ldiff] at hmem'; omega
      exact Prod.ext (Prod.ext e1 (by linarith [hmem.2.1, hmem'.2.1]))
        (Prod.ext e2 (by linarith))
  have h2 : S2.card ≤ (A.product A).card := by
    refine Finset.card_le_card_of_injOn (s := S2) (t := A.product A)
      (fun z => (z.1.1, z.2.1)) ?_ ?_
    · intro z hz
      have hmem := Finset.mem_filter.mp hz
      have hq := Finset.mem_product.mp hmem.1
      have hq1 := Finset.mem_product.mp hq.1
      have hq2 := Finset.mem_product.mp hq.2
      exact Finset.mem_product.mpr ⟨hq1.1, hq2.1⟩
    · intro z hz z' hz' heq
      have hmem := Finset.mem_filter.mp hz
      have hmem' := Finset.mem_filter.mp hz'
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨e1, e2⟩
      have hy1 : z.2.2 = z.1.1 - z.1.2 + z.2.1 := by dsimp [ldiff] at hmem; omega
      have hy2 : z'.2.2 = z'.1.1 - z'.1.2 + z'.2.1 := by dsimp [ldiff] at hmem'; omega
      exact Prod.ext (Prod.ext e1 (by linarith [hmem.2.1, hmem'.2.1]))
        (Prod.ext e2 (by linarith))
  have h3 : S3.card ≤ (A.product A).card := by
    refine Finset.card_le_card_of_injOn (s := S3) (t := A.product A)
      (fun z => (z.1.2, z.1.1)) ?_ ?_
    · intro z hz
      have hmem := Finset.mem_filter.mp hz
      have hq := Finset.mem_product.mp hmem.1
      have hq1 := Finset.mem_product.mp hq.1
      exact Finset.mem_product.mpr ⟨hq1.2, hq1.1⟩
    · intro z hz z' hz' heq
      have hmem := Finset.mem_filter.mp hz
      have hmem' := Finset.mem_filter.mp hz'
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨e1, e2⟩
      have hpsi : z.1.2 + z.2.2 = z'.1.2 + z'.2.2 := by
        have hsub : 3 * P.coeff 3 * ((z.1.2 + z.2.2) - (z'.1.2 + z'.2.2)) = 0 := by
          linear_combination hmem.2.1 - hmem'.2.1
        rcases mul_eq_zero.mp hsub with hh | hh
        · exact absurd hh (by positivity)
        · linarith
      have hy1 : z.2.2 = z.1.1 - z.1.2 + z.2.1 := by dsimp [ldiff] at hmem; omega
      have hy2 : z'.2.2 = z'.1.1 - z'.1.2 + z'.2.1 := by dsimp [ldiff] at hmem'; omega
      exact Prod.ext (Prod.ext e2 e1) (Prod.ext (by linarith) (by linarith))
  have hq : A.card * A.card = (A.product A).card := (Finset.card_product A A).symm
  calc c2 P A 0 = S0.card := rfl
    _ ≤ (S1 ∪ S2 ∪ S3).card := hc1
    _ ≤ S1.card + S2.card + S3.card := hu
    _ ≤ 3 * (A.card * A.card) := by omega
    _ = 3 * A.card ^ 2 := by ring

/-! ### From the counting lemmas to the eighth moment (Lemma B3 and the corollary). -/

lemma pdiff_natAbs_le (P : Polynomial ℤ) (hP : P.natDegree = 3) {M : ℕ} (hM : 1 ≤ M)
    (A : Finset ℤ) (hA : A ⊆ Finset.Icc 1 (M : ℤ)) (z : (ℤ × ℤ) × (ℤ × ℤ))
    (hz : z ∈ (A.product A).product (A.product A)) :
    ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs ≤ 4 * KZ P * M ^ 3 := by
  have hq := Finset.mem_product.mp hz
  have hq1 := Finset.mem_product.mp hq.1
  have hq2 := Finset.mem_product.mp hq.2
  have ha1 := Finset.mem_Icc.mp (hA hq1.1)
  have ha2 := Finset.mem_Icc.mp (hA hq1.2)
  have ha3 := Finset.mem_Icc.mp (hA hq2.1)
  have ha4 := Finset.mem_Icc.mp (hA hq2.2)
  have h1 := eval_sub_natAbs_le P hP hM ha1.1 ha1.2 ha2.1 ha2.2
  have h2 := eval_sub_natAbs_le P hP hM ha3.1 ha3.2 ha4.1 ha4.2
  have h3 := Int.natAbs_add_le (P.eval z.1.1 - P.eval z.1.2) (P.eval z.2.1 - P.eval z.2.2)
  calc ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs
      ≤ (P.eval z.1.1 - P.eval z.1.2).natAbs + (P.eval z.2.1 - P.eval z.2.2).natAbs := h3
    _ ≤ 2 * KZ P * M ^ 3 + 2 * KZ P * M ^ 3 := Nat.add_le_add h1 h2
    _ = 4 * KZ P * M ^ 3 := by ring

lemma ldiff_mem_Icc {M : ℕ} (A : Finset ℤ) (hA : A ⊆ Finset.Icc 1 (M : ℤ))
    (z : (ℤ × ℤ) × (ℤ × ℤ)) (hz : z ∈ (A.product A).product (A.product A)) :
    ldiff z ∈ Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)) := by
  have hq := Finset.mem_product.mp hz
  have hq1 := Finset.mem_product.mp hq.1
  have hq2 := Finset.mem_product.mp hq.2
  have ha1 := Finset.mem_Icc.mp (hA hq1.1)
  have ha2 := Finset.mem_Icc.mp (hA hq1.2)
  have ha3 := Finset.mem_Icc.mp (hA hq2.1)
  have ha4 := Finset.mem_Icc.mp (hA hq2.2)
  rw [Finset.mem_Icc]
  dsimp [ldiff]
  omega

lemma c2_le_real (P : Polynomial ℤ) (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) {C₀ : ℝ}
    (hC₀ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ (ε / 6))
    {M : ℕ} (hM : 1 ≤ M) (A : Finset ℤ) (hA : A ⊆ Finset.Icc 1 (M : ℤ))
    {l : ℤ} (hl : l ≠ 0) :
    (c2 P A l : ℝ) ≤ 8 * C₀ ^ 2 * ((4 * KZ P * M ^ 3 : ℕ) : ℝ) ^ (ε / 3) := by
  classical
  have hC₀pos : 0 < C₀ := by
    have h1 := hC₀ 1 (by norm_num)
    have h2 : ((1 : ℕ).divisors.card : ℝ) = 1 := by simp
    have h3 : ((1 : ℕ) : ℝ) ^ (ε / 6) = 1 := by simp
    rw [h2, h3] at h1
    linarith
  set V : ℕ := 4 * KZ P * M ^ 3
  have hVnn : (0 : ℝ) ≤ (V : ℝ) := by positivity
  by_cases h0 : c2 P A l = 0
  · simp [h0]; positivity
  · have hne : ((A.product A).product (A.product A)).filter
        (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
          (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = l ∧ ldiff z = 0) |>.Nonempty := by
      rw [← Finset.card_ne_zero]
      exact h0
    obtain ⟨z, hz⟩ := hne
    have hzf := Finset.mem_filter.mp hz
    have hpd : ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs ≤ V := by
      have := pdiff_natAbs_le P hP hM A hA z hzf.1
      exact this
    have hlV : l.natAbs ≤ V := by rw [← hzf.2.1]; exact hpd
    have hn : 0 < l.natAbs := Int.natAbs_pos.mpr hl
    have h1 : c2 P A l ≤ 8 * tau3 l.natAbs := c2_le_tau3 P hP A hl
    have h2 : tau3 l.natAbs ≤ (l.natAbs.divisors.card) ^ 2 := tau3_le_sq _
    have ha : (c2 P A l : ℝ) ≤ 8 * ((l.natAbs.divisors.card : ℝ)) ^ 2 := by
      have : c2 P A l ≤ 8 * (l.natAbs.divisors.card) ^ 2 := le_trans h1 (Nat.mul_le_mul_left 8 h2)
      exact_mod_cast this
    have h3 : (l.natAbs.divisors.card : ℝ) ≤ C₀ * (l.natAbs : ℝ) ^ (ε / 6) := hC₀ _ hn
    have h4 : (l.natAbs : ℝ) ≤ (V : ℝ) := by exact_mod_cast hlV
    have h5 : (l.natAbs : ℝ) ^ (ε / 6) ≤ (V : ℝ) ^ (ε / 6) :=
      Real.rpow_le_rpow (by positivity) h4 (by linarith)
    have h6 : (l.natAbs.divisors.card : ℝ) ≤ C₀ * (V : ℝ) ^ (ε / 6) := by nlinarith
    have h7 : ((l.natAbs.divisors.card : ℝ)) ^ 2 ≤ (C₀ * (V : ℝ) ^ (ε / 6)) ^ 2 := by
      nlinarith
    have h8 : (c2 P A l : ℝ) ≤ 8 * (C₀ * (V : ℝ) ^ (ε / 6)) ^ 2 := by nlinarith
    have h9 : (C₀ * (V : ℝ) ^ (ε / 6)) ^ 2 = C₀ ^ 2 * ((V : ℝ) ^ (ε / 6)) ^ 2 := by ring
    have h10 : ((V : ℝ) ^ (ε / 6)) ^ 2 = (V : ℝ) ^ (ε / 3) := by
      rw [← Real.rpow_natCast]
      rw [rpow_rpow_mul (V : ℝ) hVnn]
      congr 1
      ring
    calc (c2 P A l : ℝ) ≤ 8 * (C₀ * (V : ℝ) ^ (ε / 6)) ^ 2 := h8
      _ = 8 * C₀ ^ 2 * ((V : ℝ) ^ (ε / 6)) ^ 2 := by rw [h9]; ring
      _ = 8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) := by rw [h10]

lemma rfun_zero_bound (P : Polynomial ℤ) (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) {C₀ : ℝ}
    (hC₀ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ (ε / 6))
    {M : ℕ} (hM : 1 ≤ M) (A : Finset ℤ) (hA : A ⊆ Finset.Icc 1 (M : ℤ)) :
    (rfun P A 0 : ℝ) ≤
      (9 + 6 * C₀ * ((4 * KZ P * M ^ 3 : ℕ) : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 2 := by
  classical
  have hC₀pos : 0 < C₀ := by
    have h1 := hC₀ 1 (by norm_num)
    have h2 : ((1 : ℕ).divisors.card : ℝ) = 1 := by simp
    have h3 : ((1 : ℕ) : ℝ) ^ (ε / 6) = 1 := by simp
    rw [h2, h3] at h1
    linarith
  set V : ℕ := 4 * KZ P * M ^ 3
  have hVnn : (0 : ℝ) ≤ (V : ℝ) := by positivity
  set B := A.product A
  have h1 : rfun P A 0 = ∑ p ∈ B, rho P A (-(P.eval p.1 - P.eval p.2)) := by
    unfold rfun rho
    rw [Finset.card_filter]
    have h2 : (∑ z ∈ B.product B,
        if (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = 0 then (1 : ℕ) else 0) =
        ∑ p ∈ B, ∑ q ∈ B,
          (if (P.eval p.1 - P.eval p.2) + (P.eval q.1 - P.eval q.2) = 0 then (1 : ℕ) else 0) :=
      by rw [← Finset.sum_product B B (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        if (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = 0 then (1 : ℕ) else 0)]
         rfl
    rw [h2]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have h3 : (∑ q ∈ B, if (P.eval p.1 - P.eval p.2) + (P.eval q.1 - P.eval q.2) = 0 then (1 : ℕ) else 0) =
        (B.filter (fun q => (P.eval p.1 - P.eval p.2) + (P.eval q.1 - P.eval q.2) = 0)).card := by
      rw [Finset.card_filter]
    rw [h3]
    have h4 : (B.filter (fun q => (P.eval p.1 - P.eval p.2) + (P.eval q.1 - P.eval q.2) = 0)) =
        (A.product A).filter (fun q : ℤ × ℤ => P.eval q.1 - P.eval q.2 = -(P.eval p.1 - P.eval p.2)) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · intro h
        refine ⟨h.1, ?_⟩
        linarith [h.2]
      · intro h
        refine ⟨h.1, ?_⟩
        linarith [h.2]
    rw [h4]
  have h1' : (rfun P A 0 : ℝ) = ∑ p ∈ B, (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ) := by
    rw [h1]
    push_cast
    rfl
  rw [h1']
  have hsplit : (∑ p ∈ B, (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ)) =
      (∑ p ∈ B.filter (fun p => P.eval p.1 - P.eval p.2 = 0),
        (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ)) +
      (∑ p ∈ B.filter (fun p => ¬ (P.eval p.1 - P.eval p.2 = 0)),
        (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not B (fun p => P.eval p.1 - P.eval p.2 = 0)
      (fun p => (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ))).symm
  rw [hsplit]
  have hz0 : (∑ p ∈ B.filter (fun p => P.eval p.1 - P.eval p.2 = 0),
      (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ)) ≤ 9 * (A.card : ℝ) ^ 2 := by
    have h5 : (∑ p ∈ B.filter (fun p => P.eval p.1 - P.eval p.2 = 0),
        (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ)) ≤
        ∑ _p ∈ B.filter (fun p => P.eval p.1 - P.eval p.2 = 0), (3 * (A.card : ℝ)) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hp' := Finset.mem_filter.mp hp
      have : -(P.eval p.1 - P.eval p.2) = 0 := by linarith [hp'.2]
      rw [this]
      have := rho_zero_le P hP A
      exact_mod_cast this
    refine h5.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h6 : (B.filter (fun p => P.eval p.1 - P.eval p.2 = 0)).card = rho P A 0 := rfl
    have h7 : (rho P A 0 : ℝ) ≤ 3 * (A.card : ℝ) := by
      have := rho_zero_le P hP A
      exact_mod_cast this
    rw [h6]
    nlinarith
  have hz1 : (∑ p ∈ B.filter (fun p => ¬ (P.eval p.1 - P.eval p.2 = 0)),
      (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ)) ≤
      6 * C₀ * (V : ℝ) ^ (ε / 6) * (A.card : ℝ) ^ 2 := by
    have h5 : (∑ p ∈ B.filter (fun p => ¬ (P.eval p.1 - P.eval p.2 = 0)),
        (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ)) ≤
        ∑ _p ∈ B.filter (fun p => ¬ (P.eval p.1 - P.eval p.2 = 0)),
          (6 * C₀ * (V : ℝ) ^ (ε / 6)) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hp' := Finset.mem_filter.mp hp
      have hne : -(P.eval p.1 - P.eval p.2) ≠ 0 := by
        intro h0
        apply hp'.2
        linarith
      have h8 := rho_le_of_ne_zero P hP A hne
      have h9 : 0 < (-(P.eval p.1 - P.eval p.2)).natAbs := Int.natAbs_pos.mpr hne
      have h10 : ((-(P.eval p.1 - P.eval p.2)).natAbs.divisors.card : ℝ) ≤
          C₀ * ((-(P.eval p.1 - P.eval p.2)).natAbs : ℝ) ^ (ε / 6) := hC₀ _ h9
      have h11 : ((-(P.eval p.1 - P.eval p.2)).natAbs : ℝ) ≤ (V : ℝ) := by
        have hpB := Finset.mem_product.mp hp'.1
        have hpd := pdiff_natAbs_le P hP hM A hA ((p.1, p.2), (p.1, p.2)) (Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hpB.1, hpB.2⟩, Finset.mem_product.mpr ⟨hpB.1, hpB.2⟩⟩)
        have h12 : (P.eval p.1 - P.eval p.2).natAbs ≤ V := by
          have : (P.eval p.1 - P.eval p.2) + (P.eval p.1 - P.eval p.2) =
              2 * (P.eval p.1 - P.eval p.2) := by ring
          have h13 := hpd
          rw [this] at h13
          have h14 : (2 * (P.eval p.1 - P.eval p.2)).natAbs =
              2 * (P.eval p.1 - P.eval p.2).natAbs := by
            rw [Int.natAbs_mul]; simp
          omega
        have h15 : (-(P.eval p.1 - P.eval p.2)).natAbs = (P.eval p.1 - P.eval p.2).natAbs :=
          Int.natAbs_neg _
        rw [h15]
        exact_mod_cast h12
      have h16 : ((-(P.eval p.1 - P.eval p.2)).natAbs : ℝ) ^ (ε / 6) ≤ (V : ℝ) ^ (ε / 6) :=
        Real.rpow_le_rpow (by positivity) h11 (by linarith)
      have h17 : ((-(P.eval p.1 - P.eval p.2)).natAbs.divisors.card : ℝ) ≤
          C₀ * (V : ℝ) ^ (ε / 6) := by nlinarith
      have h18 : (rho P A (-(P.eval p.1 - P.eval p.2)) : ℝ) ≤
          6 * ((-(P.eval p.1 - P.eval p.2)).natAbs.divisors.card : ℝ) := by
        have h8' : rho P A (-(P.eval p.1 - P.eval p.2)) ≤
            6 * (-(P.eval p.1 - P.eval p.2)).natAbs.divisors.card := by omega
        exact_mod_cast h8'
      nlinarith
    refine h5.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((B.filter (fun p => ¬ (P.eval p.1 - P.eval p.2 = 0))).card : ℝ) ≤
        (A.card : ℝ) ^ 2 := by
      have hsub : (B.filter (fun p => ¬ (P.eval p.1 - P.eval p.2 = 0))).card ≤ B.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hB : (B.card : ℝ) = (A.card : ℝ) ^ 2 := by
        dsimp [B]; rw [Finset.card_product]; push_cast; ring
      have hsub' : ((B.filter (fun p => ¬ (P.eval p.1 - P.eval p.2 = 0))).card : ℝ) ≤
          (B.card : ℝ) := by exact_mod_cast hsub
      linarith
    have hnn : 0 ≤ 6 * C₀ * (V : ℝ) ^ (ε / 6) := by positivity
    nlinarith
  linarith

/-! ### The two-parameter sum and the slicing identity. -/

noncomputable def Fc (P : Polynomial ℤ) (A : Finset ℤ) (α β : ℝ) : ℂ :=
  ∑ x ∈ A, eZ (P.eval x) α * eZ x β

lemma norm_eZ (m : ℤ) (α : ℝ) : ‖eZ m α‖ = 1 := by
  dsimp [eZ]
  rw [Complex.norm_exp]
  simp

lemma eZ_mul_neg (m n : ℤ) (α : ℝ) : eZ m α * eZ (-n) α = eZ (m - n) α := by
  rw [← eZ_add]
  congr 1

lemma Fc_pair (α β : ℝ) (f : ℤ → ℤ) (x y : ℤ) :
    (eZ (f x) α * eZ x β) * (starRingEnd ℂ) (eZ (f y) α * eZ y β) =
      eZ (f x - f y) α * eZ (x - y) β := by
  simp only [map_mul, conj_eZ]
  calc _ = (eZ (f x) α * eZ (-(f y)) α) * (eZ x β * eZ (-y) β) := by ring
    _ = eZ (f x - f y) α * eZ (x - y) β := by rw [eZ_mul_neg, eZ_mul_neg]

lemma norm_pow_four_Fc (P : Polynomial ℤ) (A : Finset ℤ) (α β : ℝ) :
    ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) =
      ∑ z ∈ (A.product A).product (A.product A),
        eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α * eZ (ldiff z) β := by
  have hpow : ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) = (((‖Fc P A α β‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by
    push_cast; ring
  rw [hpow]
  unfold Fc
  rw [norm_sq_sum (fun x => eZ (P.eval x) α * eZ x β)]
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product (A.product A) (A.product A)
    (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
      (eZ (P.eval z.1.1) α * eZ z.1.1 β * (starRingEnd ℂ) (eZ (P.eval z.1.2) α * eZ z.1.2 β)) *
      (eZ (P.eval z.2.1) α * eZ z.2.1 β * (starRingEnd ℂ) (eZ (P.eval z.2.2) α * eZ z.2.2 β)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Fc_pair α β P.eval z.1.1 z.1.2, Fc_pair α β P.eval z.2.1 z.2.2]
  have h1 : eZ (P.eval z.1.1 - P.eval z.1.2) α * eZ (P.eval z.2.1 - P.eval z.2.2) α =
      eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α := (eZ_add _ _ α).symm
  have h2 : eZ (z.1.1 - z.1.2) β * eZ (z.2.1 - z.2.2) β = eZ (ldiff z) β := by
    have h3 : ldiff z = (z.1.1 - z.1.2) + (z.2.1 - z.2.2) := by dsimp [ldiff]; ring
    rw [h3, eZ_add]
  calc _ = (eZ (P.eval z.1.1 - P.eval z.1.2) α * eZ (P.eval z.2.1 - P.eval z.2.2) α) *
        (eZ (z.1.1 - z.1.2) β * eZ (z.2.1 - z.2.2) β) := by ring
    _ = _ := by rw [h1, h2]

set_option maxHeartbeats 3200000 in
lemma Fc_integrand (P : Polynomial ℤ) (A : Finset ℤ) (α β : ℝ) (h : ℤ) :
    eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) =
      ∑ z ∈ (A.product A).product (A.product A),
        eZ (-h) β * (eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α *
          eZ (ldiff z) β) := by
  rw [norm_pow_four_Fc, Finset.mul_sum]

lemma integral_Fc_term (α : ℝ) (h : ℤ) (a b : ℤ) :
    (∫ β in (0 : ℝ)..1, eZ (-h) β * (eZ a α * eZ b β)) = if b = h then eZ a α else 0 := by
  have h2 : (fun β : ℝ => eZ (-h) β * (eZ a α * eZ b β)) = fun β : ℝ => eZ a α * eZ (b - h) β := by
    ext β
    have h3 : eZ (b - h) β = eZ b β * eZ (-h) β := by
      rw [← eZ_add]; congr 1
    rw [h3]; ring
  rw [h2, intervalIntegral.integral_const_mul]
  have h3 : (∫ β in (0 : ℝ)..1, eZ (b - h) β) = if b - h = 0 then (1 : ℂ) else 0 :=
    integral_exp_two_pi_mul_I_int (b - h)
  rw [h3]
  by_cases hz : b = h
  · have : b - h = 0 := by omega
    simp [hz, this]
  · have : b - h ≠ 0 := by omega
    simp [hz, this]

set_option maxHeartbeats 3200000 in
lemma integral_Fc_pow_four (P : Polynomial ℤ) (A : Finset ℤ) (α : ℝ) (h : ℤ) :
    (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
      ∑ z ∈ (A.product A).product (A.product A),
        (if ldiff z = h then
          eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α else 0) := by
  have hcongr : (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
      ∫ β in (0 : ℝ)..1, ∑ z ∈ (A.product A).product (A.product A),
        eZ (-h) β * (eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α *
          eZ (ldiff z) β) :=
    intervalIntegral.integral_congr (fun β _ => Fc_integrand P A α β h)
  rw [hcongr]
  have hint : ∀ z ∈ (A.product A).product (A.product A),
      IntervalIntegrable (fun β : ℝ => eZ (-h) β *
        (eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α * eZ (ldiff z) β))
        volume 0 1 := by
    intro z _
    exact Continuous.intervalIntegrable (μ := volume)
      ((continuous_eZ (-h)).mul
        (continuous_const.mul (continuous_eZ (ldiff z)))) 0 1
  rw [intervalIntegral_finset_sum ((A.product A).product (A.product A))
    (fun z β => eZ (-h) β * (eZ ((P.eval z.1.1 - P.eval z.1.2) +
      (P.eval z.2.1 - P.eval z.2.2)) α * eZ (ldiff z) β)) (by norm_num : (0 : ℝ) ≤ 1) hint]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  exact integral_Fc_term α h
    ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) (ldiff z)

lemma norm_pow_four_eq_sum (P : Polynomial ℤ) (A : Finset ℤ) (α : ℝ) :
    ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ) =
      ∑ z ∈ (A.product A).product (A.product A),
        eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α := by
  have hpow : ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ) =
      (((‖∑ x ∈ A, ePZ P x α‖ ^ 2 : ℝ) : ℂ)) ^ 2 := by push_cast; ring
  rw [hpow, norm_sq_sum]
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product (A.product A) (A.product A)
    (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
      (ePZ P z.1.1 α * (starRingEnd ℂ) (ePZ P z.1.2 α)) *
      (ePZ P z.2.1 α * (starRingEnd ℂ) (ePZ P z.2.2 α)))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [ePZ_mul_conj]
  rw [eZ_add]

lemma sum_integral_Fc (P : Polynomial ℤ) (A : Finset ℤ) {M : ℕ}
    (hA : A ⊆ Finset.Icc 1 (M : ℤ)) (α : ℝ) :
    ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ) =
      ∑ h ∈ Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)),
        ∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) := by
  rw [norm_pow_four_eq_sum P A α]
  have h1 : (∑ z ∈ (A.product A).product (A.product A),
      eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α) =
      ∑ z ∈ (A.product A).product (A.product A),
        ∑ h ∈ Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)),
          (if ldiff z = h then
            eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α else 0) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hz' := ldiff_mem_Icc A hA z hz
    rw [Finset.sum_ite_eq]
    simp [hz']
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  exact (integral_Fc_pow_four P A α h).symm

/-! ### The eighth moment on arbitrary support: `I₈ ≤ C M^{1+ε} |A|⁴` (Hughes–Wooley). -/

lemma eZ_zero (α : ℝ) : eZ 0 α = 1 := by
  dsimp [eZ]
  simp

lemma continuous_Fc (P : Polynomial ℤ) (A : Finset ℤ) (α : ℝ) :
    Continuous (fun β : ℝ => Fc P A α β) :=
  continuous_fsum A (fun x β => eZ (P.eval x) α * eZ x β)
    (fun x _ => continuous_const.mul (continuous_eZ x))

set_option maxHeartbeats 3200000 in
theorem hughes_wooley_cubic (P : Polynomial ℤ) (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 8 ≤
        C * (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4 := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / 6) (by linarith)
  set KZc : ℝ := (KZ P : ℝ)
  set K1 : ℝ := 3 * (9 + 6 * C₀ * (4 * KZc) ^ (ε / 6)) + 8 * C₀ ^ 2 * (4 * KZc) ^ (ε / 3)
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨9 * K1, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  set V : ℕ := 4 * KZ P * M ^ 3
  have hVnn : (0 : ℝ) ≤ (V : ℝ) := by positivity
  set S : ℝ → ℂ := fun α => ∑ x ∈ A, ePZ P x α
  set H : Finset ℤ := Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ))
  set W : Finset ℤ := Finset.Icc (-(V : ℤ)) (V : ℤ)
  -- Step 1: the slicing identity
  have hI : ((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ) : ℂ) =
      ∑ h ∈ H, ∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    have h8 : ∀ α : ℝ, ((‖S α‖ ^ 8 : ℝ) : ℂ) = ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        ∑ h ∈ H, ∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) := by
      intro α
      have h1 : ((‖S α‖ ^ 8 : ℝ) : ℂ) = ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((‖S α‖ ^ 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, sum_integral_Fc P A hA α]
    rw [intervalIntegral.integral_congr (fun α _ => h8 α)]
    have hmul : ∀ α : ℝ, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∑ h ∈ H, ∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
        ∑ h ∈ H, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
          (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) := by
      intro α
      exact Finset.mul_sum _ _ _
    rw [intervalIntegral.integral_congr (fun α _ => hmul α)]
    refine intervalIntegral_finset_sum H
      (fun h α => ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)))
      (by norm_num) ?_
    intro h _
    have hc1 : Continuous (fun α : ℝ => ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))) := by
      have hh : (fun α : ℝ => ∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
          fun α : ℝ => ∑ z ∈ (A.product A).product (A.product A),
            (if ldiff z = h then
              eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α else 0) := by
        ext α
        exact integral_Fc_pow_four P A α h
      refine (Complex.continuous_ofReal.comp ((continuous_sum_ePZ P A).norm.pow 4)).mul ?_
      rw [hh]
      refine continuous_fsum ((A.product A).product (A.product A))
        (fun z α => if ldiff z = h then
          eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α else 0) (fun z _ => ?_)
      by_cases hz : ldiff z = h
      · simp only [hz, ↓reduceIte]
        exact continuous_eZ _
      · simp only [hz, ↓reduceIte]
        exact continuous_const
    exact Continuous.intervalIntegrable (μ := volume) hc1 0 1
  -- Step 3: the `h = 0` slice is the linear-slice sum
  have hc2eq : ∀ l : ℤ, ((((A.product A).product (A.product A)).filter
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) => ldiff z = 0)).filter
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = l)).card = c2 P A l := by
    intro l
    unfold c2
    congr 1
    rw [Finset.filter_filter]
    refine Finset.filter_congr (fun z _ => ?_)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  have hmemW : ∀ z ∈ (A.product A).product (A.product A),
      (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) ∈ W := by
    intro z hz
    have h5 := pdiff_natAbs_le P hP hM1 A hA z hz
    have h6 : |(P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)| ≤ (V : ℤ) := by
      have h7 : (((P.eval z.1.1 - P.eval z.1.2) +
          (P.eval z.2.1 - P.eval z.2.2)).natAbs : ℤ) ≤ (V : ℤ) := by exact_mod_cast h5
      rwa [Int.natCast_natAbs] at h7
    have := abs_le.mp h6
    rw [Finset.mem_Icc]
    omega
  have hexp : ∀ α : ℝ, ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) =
      ∑ l ∈ W, (c2 P A l : ℂ) * eZ l α := by
    intro α
    rw [← intervalIntegral.integral_ofReal]
    have h1 := integral_Fc_pow_four P A α 0
    have h2 : (∫ β in (0 : ℝ)..1, ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
        ∫ β in (0 : ℝ)..1, eZ (-(0 : ℤ)) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr (fun β _ => ?_)
      rw [show (-(0 : ℤ)) = 0 by ring, eZ_zero]
      ring
    rw [h2, h1]
    have h3 : (∑ z ∈ (A.product A).product (A.product A),
        if ldiff z = 0 then
          eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α else 0) =
        ∑ z ∈ ((A.product A).product (A.product A)).filter
            (fun z : (ℤ × ℤ) × (ℤ × ℤ) => ldiff z = 0),
          eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α := by
      rw [Finset.sum_filter]
    rw [h3]
    have h4 := sum_comp_eq_sum_fiber
      (((A.product A).product (A.product A)).filter
        (fun z : (ℤ × ℤ) × (ℤ × ℤ) => ldiff z = 0)) W
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2))
      (fun l => eZ l α) (fun z hz => hmemW z (Finset.mem_filter.mp hz).1)
    rw [h4]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hc2eq l]
  -- Step 2: each slice is bounded by the `h = 0` slice
  have hcont_inner : Continuous (fun α : ℝ => ∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4) := by
    have h1 : Continuous (fun α : ℝ => ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) := by
      have h2 : (fun α : ℝ => ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
          fun α : ℝ => ∑ l ∈ W, (c2 P A l : ℂ) * eZ l α := by
        ext α
        exact hexp α
      rw [h2]
      exact continuous_fsum W (fun l α => (c2 P A l : ℂ) * eZ l α)
        (fun l _ => continuous_const.mul (continuous_eZ l))
    have h3 : (fun α : ℝ => (((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)).re) =
        fun α : ℝ => ∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 := by
      ext α
      simp
    rw [← h3]
    exact Complex.continuous_re.comp h1
  have hinner : ∀ (h : ℤ) (α : ℝ),
      ‖∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)‖ ≤
        ∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 := by
    intro h α
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall (fun β _ => ?_)) ?_
    · have hb : ‖eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)‖ = ‖Fc P A α β‖ ^ 4 := by
        rw [norm_mul, norm_eZ, one_mul]
        have h5 : ‖((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)‖ = ‖‖Fc P A α β‖ ^ 4‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [h5, Real.norm_of_nonneg (by positivity)]
      exact le_of_eq hb
    · exact Continuous.intervalIntegrable (μ := volume) ((continuous_Fc P A α).norm.pow 4) 0 1
  have hterm : ∀ h ∈ H,
      ‖∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))‖ ≤
      ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 4 * (∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4) := by
    intro h _
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall (fun α _ => ?_)) ?_
    · have h5 : ‖((‖S α‖ ^ 4 : ℝ) : ℂ)‖ = ‖S α‖ ^ 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [norm_mul, h5]
      exact mul_le_mul_of_nonneg_left (hinner h α) (by positivity)
    · exact Continuous.intervalIntegrable (μ := volume)
        (((continuous_sum_ePZ P A).norm.pow 4).mul hcont_inner) 0 1
  set J : ℝ := ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 4 * (∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4)
  have hsum : ‖∑ h ∈ H, ∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
      (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))‖ ≤ (H.card : ℝ) * J := by
    calc ‖∑ h ∈ H, ∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
          (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))‖
        ≤ ∑ h ∈ H, ‖∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
            (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))‖ :=
          norm_sum_le H _
      _ ≤ ∑ _h ∈ H, J := Finset.sum_le_sum (fun h hh => hterm h hh)
      _ = (H.card : ℝ) * J := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (H.card : ℝ) = 8 * (M : ℝ) + 1 := by
    have h1 : (4 * (M : ℤ) + 1 - -(4 * (M : ℤ))).toNat = 8 * M + 1 := by omega
    rw [show H = Finset.Icc (-(4 * (M : ℤ))) (4 * (M : ℤ)) from rfl, Int.card_Icc, h1]
    push_cast
    ring
  have hmain : ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 ≤ (8 * (M : ℝ) + 1) * J := by
    have h1 : ‖((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ) : ℂ)‖ ≤ (H.card : ℝ) * J := by
      rw [hI]; exact hsum
    have h2 : ‖((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ) : ℂ)‖ = ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 := by
      have h3 : ‖((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ) : ℂ)‖ =
          ‖(∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [h3, Real.norm_of_nonneg]
      exact intervalIntegral.integral_nonneg (by norm_num) (fun α _ => by positivity)
    rw [hcard] at h1
    linarith
  have hJc : ((J : ℝ) : ℂ) = ∑ l ∈ W, (c2 P A l : ℂ) * (rfun P A (-l) : ℂ) := by
    have h1 : ((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 4 *
        (∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4) : ℝ) : ℂ) =
        ∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
          ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr (fun α _ => ?_)
      push_cast
      ring
    dsimp [J]
    rw [h1]
    have h2 : (fun α : ℝ => ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
        fun α : ℝ => ∑ l ∈ W, ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((c2 P A l : ℂ) * eZ l α) := by
      ext α
      rw [hexp α, Finset.mul_sum]
    rw [h2]
    rw [intervalIntegral_finset_sum W
      (fun l α => ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((c2 P A l : ℂ) * eZ l α)) (by norm_num)]
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      have h3 : (∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((c2 P A l : ℂ) * eZ l α)) =
          (c2 P A l : ℂ) * ∫ α in (0 : ℝ)..1, eZ l α * ((‖S α‖ ^ 4 : ℝ) : ℂ) := by
        have h4 : (fun α : ℝ => ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((c2 P A l : ℂ) * eZ l α)) =
            fun α : ℝ => (c2 P A l : ℂ) * (eZ l α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) := by
          ext α; ring
        rw [h4, intervalIntegral.integral_const_mul]
      rw [h3, integral_eZ_mul_norm_pow_four P A l]
    · intro l _
      refine Continuous.intervalIntegrable (μ := volume) ?_ 0 1
      exact (Complex.continuous_ofReal.comp ((continuous_sum_ePZ P A).norm.pow 4)).mul
        (continuous_const.mul (continuous_eZ l))
  have hJ : J = ∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ) := by
    have h1 : ((J : ℝ) : ℂ) = ((∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ) : ℝ) : ℂ) := by
      rw [hJc]
      push_cast
      rfl
    exact Complex.ofReal_inj.mp h1
  -- Step 4: bound the linear-slice sum
  have hc2z : (c2 P A 0 : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 := by
    have := c2_zero_le P hP A
    exact_mod_cast this
  have hrfun0 : (rfun P A 0 : ℝ) ≤
      (9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 2 :=
    rfun_zero_bound P hP hε hC₀ hM1 A hA
  have hsplit : (∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) =
      (∑ l ∈ W.filter (fun l => l = 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) +
      (∑ l ∈ W.filter (fun l => l ≠ 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not W (fun l => l = 0)
      (fun l => (c2 P A l : ℝ) * (rfun P A (-l) : ℝ))).symm
  have hbound : (∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) ≤
      3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) +
        8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4 := by
    rw [hsplit]
    have h0 : W.filter (fun l : ℤ => l = 0) = {0} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · intro h; subst h
        refine ⟨?_, rfl⟩
        have hVint : (0 : ℤ) ≤ (V : ℤ) := Nat.cast_nonneg V
        have hW : W = Finset.Icc (-(V : ℤ)) (V : ℤ) := rfl
        rw [hW, Finset.mem_Icc]
        omega
    have hfirst : (∑ l ∈ W.filter (fun l => l = 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) ≤
        3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) := by
      rw [h0, Finset.sum_singleton]
      simp only [neg_zero]
      have h2 : 0 ≤ (rfun P A 0 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hneg : (∑ l ∈ W, (rfun P A (-l) : ℝ)) = ∑ l ∈ W, (rfun P A l : ℝ) := by
      refine Finset.sum_bij (fun l _ => -l) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
      · intro l₁ _ l₂ _ h; omega
      · intro l hl; refine ⟨-l, ?_, by ring⟩
        rw [Finset.mem_Icc] at hl ⊢; omega
      · intro l _; simp
    have hsumr : (∑ l ∈ W, (rfun P A l : ℝ)) = ((A.product A).card : ℝ) ^ 2 :=
      sum_rfun_eq P A (V : ℤ) (fun z hz => by
        have := pdiff_natAbs_le P hP hM1 A hA z hz
        exact_mod_cast this)
    have hZ4 : ((A.product A).card : ℝ) ^ 2 = (A.card : ℝ) ^ 4 := by
      have hc : ((A.product A).card : ℝ) = (A.card : ℝ) * (A.card : ℝ) := by
        exact_mod_cast (Finset.card_product A A)
      rw [hc]; ring
    have hsecond : (∑ l ∈ W.filter (fun l => l ≠ 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) ≤
        8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4 := by
      have h1 : (∑ l ∈ W.filter (fun l => l ≠ 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) ≤
          ∑ l ∈ W.filter (fun l => l ≠ 0),
            8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (rfun P A (-l) : ℝ) := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        have hl' := Finset.mem_filter.mp hl
        have h2 := c2_le_real P hP hε hC₀ hM1 A hA hl'.2
        have h3 : 0 ≤ (rfun P A (-l) : ℝ) := Nat.cast_nonneg _
        nlinarith
      refine h1.trans ?_
      rw [← Finset.mul_sum]
      have h4 : (∑ l ∈ W.filter (fun l => l ≠ 0), (rfun P A (-l) : ℝ)) ≤
          (A.card : ℝ) ^ 4 := by
        calc (∑ l ∈ W.filter (fun l => l ≠ 0), (rfun P A (-l) : ℝ))
            ≤ ∑ l ∈ W, (rfun P A (-l) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun l _ _ => Nat.cast_nonneg _)
          _ = ∑ l ∈ W, (rfun P A l : ℝ) := hneg
          _ = ((A.product A).card : ℝ) ^ 2 := hsumr
          _ = (A.card : ℝ) ^ 4 := hZ4
      have h5 : 0 ≤ 8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) := by positivity
      nlinarith
    linarith
  -- Step 5: assemble
  have hVcast : (V : ℝ) = (4 * KZc) * (M : ℝ) ^ 3 := by
    dsimp [V, KZc]
    push_cast
    ring
  have hV6 : (V : ℝ) ^ (ε / 6) = (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ (ε / 2) := by
    rw [hVcast, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast]
    rw [rpow_rpow_mul (M : ℝ) (by positivity)]
    congr 1
    ring
  have hV3 : (V : ℝ) ^ (ε / 3) = (4 * KZc) ^ (ε / 3) * (M : ℝ) ^ ε := by
    rw [hVcast, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast]
    rw [rpow_rpow_mul (M : ℝ) (by positivity)]
    congr 1
    ring
  have hMhalf : (M : ℝ) ^ (ε / 2) ≤ (M : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hM1r (by linarith)
  have hZ : 0 ≤ (A.card : ℝ) ^ 4 := by positivity
  have hMε : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1r hε.le
  have hmid : 3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) +
      8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4 ≤
      K1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
    have ha2 : 3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) ≤
        3 * (A.card : ℝ) ^ 2 * ((9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hrfun0 (by positivity)
    have ha4 : (V : ℝ) ^ (ε / 6) ≤ (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε := by
      rw [hV6]
      exact mul_le_mul_of_nonneg_left hMhalf (by positivity)
    have ha6 : 6 * C₀ * (V : ℝ) ^ (ε / 6) ≤ 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left ha4 (by positivity)
    have ha7 : 9 + 6 * C₀ * (V : ℝ) ^ (ε / 6) ≤
        9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) := by linarith [ha6]
    have ha1 : 3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) ≤
        3 * (9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 4 := by
      calc 3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ)
          ≤ 3 * (A.card : ℝ) ^ 2 * ((9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 2) := ha2
        _ ≤ 3 * (A.card : ℝ) ^ 2 * ((9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) *
            (A.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ha7 (by positivity)) (by positivity)
        _ = 3 * (9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 4 := by ring
    have ha5 : 8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4 =
        8 * C₀ ^ 2 * (4 * KZc) ^ (ε / 3) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
      rw [hV3]; ring
    have ha8 : 3 * (9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 4 ≤
        3 * (9 + 6 * C₀ * (4 * KZc) ^ (ε / 6)) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
      have hb1 : (9 : ℝ) ≤ 9 * (M : ℝ) ^ ε := by nlinarith
      have hb2 : 9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) ≤
          (9 + 6 * C₀ * (4 * KZc) ^ (ε / 6)) * (M : ℝ) ^ ε := by
        have hb3 : 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) =
            6 * C₀ * (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε := by ring
        nlinarith
      nlinarith
    rw [ha5]
    dsimp [K1]
    linarith
  have hlast : (8 * (M : ℝ) + 1) * (K1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) ≤
      9 * K1 * (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4 := by
    have h1 : (8 * (M : ℝ) + 1) ≤ 9 * (M : ℝ) := by linarith
    have h2 : (M : ℝ) * (M : ℝ) ^ ε = (M : ℝ) ^ (1 + ε) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    calc (8 * (M : ℝ) + 1) * (K1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4)
        ≤ 9 * (M : ℝ) * (K1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 9 * K1 * ((M : ℝ) * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 4 := by ring
      _ = 9 * K1 * (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4 := by rw [h2]
  calc ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 ≤ (8 * (M : ℝ) + 1) * J := hmain
    _ = (8 * (M : ℝ) + 1) * ∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ) := by rw [hJ]
    _ ≤ (8 * (M : ℝ) + 1) * (3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) +
        8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (8 * (M : ℝ) + 1) * (K1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
    _ ≤ 9 * K1 * (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4 := hlast

/-! ### Addendum (2026-11-30): the sixth moment `I₆ ≤ C M^ε |A|⁴` and the
    eighth moment with the factor `|A + A - A - A|`. -/

/-! ### The sixth moment on arbitrary support: `I₆ ≤ C M^ε |A|⁴`. -/

/-- The count of ordered pairs of `A` with a prescribed nonzero difference of `P`-values. -/
lemma card_pair_eval_diff_le (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ)
    {T : ℤ} (hT : T ≠ 0) :
    ((A.product A).filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = T)).card ≤
      4 * (T.natAbs.divisors).card := by
  classical
  set S := (A.product A).filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = T)
  set n := T.natAbs
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr hT
  have ha3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
  -- the factorization `P(x) - P(y) = (x - y) * F(x,y)`
  have hfac : ∀ x y : ℤ, P.eval x - P.eval y = (x - y) *
      (P.coeff 3 * (x ^ 2 + x * y + y ^ 2) + P.coeff 2 * (x + y) + P.coeff 1) := by
    intro x y
    rw [eval_cubic P hP, eval_cubic P hP]
    ring
  -- Step 1: fiber over the difference `m = x - y`
  have hmaps : ∀ z ∈ S, z.1 - z.2 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro z hz
    have hmem := Finset.mem_filter.mp hz
    have hdvd : (z.1 - z.2) ∣ T := by
      have h1 := hfac z.1 z.2
      rw [hmem.2] at h1
      exact ⟨P.coeff 3 * (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2) + P.coeff 2 * (z.1 + z.2) + P.coeff 1,
        h1⟩
    have hle : (z.1 - z.2).natAbs ≤ n := Nat.le_of_dvd (Int.natAbs_pos.mpr hT)
      (Int.natAbs_dvd_natAbs.mpr hdvd)
    have h2 : |(z.1 - z.2 : ℤ)| ≤ (n : ℤ) := by
      have h3 : ((z.1 - z.2).natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle
      rwa [Int.natCast_natAbs] at h3
    rw [Finset.mem_Icc]
    have := abs_le.mp h2
    omega
  have h1 : S.card = ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card := by
    have hsum : (∑ z ∈ S, (1 : ℕ)) = ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ∑ z ∈ S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m), (1 : ℕ) :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))).symm
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  -- Step 2: each fiber has at most two elements
  have h2 : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card ≤ 2 := by
    intro m _
    by_contra hgt
    obtain ⟨z1, z2, z3, hz1, hz2, hz3, h12, h13, h23⟩ :=
      Finset.two_lt_card_iff.mp (Nat.lt_of_not_le hgt)
    have e1 := Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1
    have e2 := Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1
    have e3 := Finset.mem_filter.mp (Finset.mem_filter.mp hz3).1
    have hm1 : z1.1 - z1.2 = m := (Finset.mem_filter.mp hz1).2
    have hm2 : z2.1 - z2.2 = m := (Finset.mem_filter.mp hz2).2
    have hm3 : z3.1 - z3.2 = m := (Finset.mem_filter.mp hz3).2
    have hm0 : m ≠ 0 := by
      intro h0
      have hz : z1.1 = z1.2 := by linarith
      have hzero : P.eval z1.1 - P.eval z1.2 = 0 := by rw [hz]; ring
      exact absurd (by linarith [hzero, e1.2] : T = 0) hT
    -- the quadratic `P(y+m) - P(y)`
    have key : ∀ y : ℤ, P.eval (y + m) - P.eval y =
        3 * P.coeff 3 * m * y ^ 2 + (3 * P.coeff 3 * m ^ 2 + 2 * P.coeff 2 * m) * y +
          (P.coeff 3 * m ^ 3 + P.coeff 2 * m ^ 2 + P.coeff 1 * m) := by
      intro y
      rw [eval_cubic P hP, eval_cubic P hP]
      ring
    have hx1 : z1.1 = z1.2 + m := by linarith
    have hx2 : z2.1 = z2.2 + m := by linarith
    have hx3 : z3.1 = z3.2 + m := by linarith
    have hv1 : P.eval (z1.2 + m) - P.eval z1.2 = T := by rw [← hx1]; exact e1.2
    have hv2 : P.eval (z2.2 + m) - P.eval z2.2 = T := by rw [← hx2]; exact e2.2
    have hv3 : P.eval (z3.2 + m) - P.eval z3.2 = T := by rw [← hx3]; exact e3.2
    have hrel : ∀ y1 y2 : ℤ, P.eval (y1 + m) - P.eval y1 = T → P.eval (y2 + m) - P.eval y2 = T →
        y1 ≠ y2 → 3 * P.coeff 3 * (y1 + y2 + m) + 2 * P.coeff 2 = 0 := by
      intro y1 y2 hA1 hA2 hne
      have hk1 := key y1
      have hk2 := key y2
      have hsub : 3 * P.coeff 3 * m * (y1 ^ 2 - y2 ^ 2) +
          (3 * P.coeff 3 * m ^ 2 + 2 * P.coeff 2 * m) * (y1 - y2) = 0 := by linarith
      have hfac2 : (y1 - y2) * (3 * P.coeff 3 * m * (y1 + y2) +
          (3 * P.coeff 3 * m ^ 2 + 2 * P.coeff 2 * m)) = 0 := by linear_combination hsub
      have h2' : 3 * P.coeff 3 * m * (y1 + y2) +
          (3 * P.coeff 3 * m ^ 2 + 2 * P.coeff 2 * m) = 0 := by
        rcases mul_eq_zero.mp hfac2 with h | h
        · exact absurd (sub_eq_zero.mp h) hne
        · exact h
      have h3 : m * (3 * P.coeff 3 * (y1 + y2 + m) + 2 * P.coeff 2) = 0 := by linear_combination h2'
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hm0
      · exact h
    have hr12 := hrel z1.2 z2.2 hv1 hv2 (fun h => h12 (Prod.ext (by linarith) h))
    have hr13 := hrel z1.2 z3.2 hv1 hv3 (fun h => h13 (Prod.ext (by linarith) h))
    have hsum : 3 * P.coeff 3 * (z2.2 - z3.2) = 0 := by linarith
    have hz23 : z2.2 = z3.2 := by
      have h3a : 3 * P.coeff 3 ≠ 0 := mul_ne_zero (by norm_num) ha3
      rcases mul_eq_zero.mp hsum with h | h
      · exact absurd h h3a
      · linarith
    exact h23 (Prod.ext (by linarith) hz23)
  -- Step 3: only the divisors of `T` contribute
  have h3 : (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card) ≤ 4 * n.divisors.card := by
    set I := Finset.Icc (-(n : ℤ)) (n : ℤ)
    have hsub : ∀ m ∈ I, m ∉ I.filter (fun m : ℤ => m ∣ T) →
        (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card = 0 := by
      intro m hm hnot
      rw [Finset.card_eq_zero]
      ext z
      constructor
      · intro hz
        have hmem := Finset.mem_filter.mp hz
        have hmemS := Finset.mem_filter.mp hmem.1
        have hdvd : (z.1 - z.2) ∣ T := by
          have h1 := hfac z.1 z.2
          rw [hmemS.2] at h1
          exact ⟨P.coeff 3 * (z.1 ^ 2 + z.1 * z.2 + z.2 ^ 2) + P.coeff 2 * (z.1 + z.2) + P.coeff 1,
            h1⟩
        rw [hmem.2] at hdvd
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hdvd⟩))
      · intro hz
        simp at hz
    have hs : (∑ m ∈ I, (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card) =
        ∑ m ∈ I.filter (fun m : ℤ => m ∣ T), (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card :=
      (Finset.sum_subset (Finset.filter_subset _ _) (fun m hm hnot => hsub m hm hnot)).symm
    rw [hs]
    calc (∑ m ∈ I.filter (fun m : ℤ => m ∣ T), (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card)
        ≤ ∑ m ∈ I.filter (fun m : ℤ => m ∣ T), 2 :=
          Finset.sum_le_sum (fun m hm => h2 m (Finset.mem_filter.mp hm).1)
      _ = ((I.filter (fun m : ℤ => m ∣ T)).card : ℕ) * 2 := by simp
      _ ≤ ((Finset.Icc 0 1).product n.divisors).card * 2 := by
          refine Nat.mul_le_mul_right 2 ?_
          refine Finset.card_le_card_of_injOn (s := I.filter (fun m : ℤ => m ∣ T))
            (t := (Finset.Icc 0 1).product n.divisors)
            (fun m => (if 0 < m then (1 : ℕ) else 0, m.natAbs)) ?_ ?_
          · intro m hm
            have hm' := Finset.mem_filter.mp hm
            refine Finset.mem_product.mpr ⟨?_, ?_⟩
            · show (if 0 < m then (1 : ℕ) else 0) ∈ Finset.Icc 0 1
              refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> (split_ifs <;> omega)
            · have hd : m.natAbs ∣ n := Int.natAbs_dvd_natAbs.mpr hm'.2
              exact Nat.mem_divisors.mpr ⟨hd, hn0⟩
          · intro m1 hm1 m2 hm2 heq
            have hsg : (if 0 < m1 then (1 : ℕ) else 0) = (if 0 < m2 then 1 else 0) :=
              congrArg Prod.fst heq
            have habs : m1.natAbs = m2.natAbs := congrArg Prod.snd heq
            have hne1 : m1 ≠ 0 := by
              intro h0
              have hm1' := Finset.mem_filter.mp hm1
              rw [h0] at hm1'
              exact absurd (zero_dvd_iff.mp hm1'.2) hT
            have hne2 : m2 ≠ 0 := by
              intro h0
              have hm2' := Finset.mem_filter.mp hm2
              rw [h0] at hm2'
              exact absurd (zero_dvd_iff.mp hm2'.2) hT
            rcases lt_trichotomy m1 0 with h | h | h
            · have ha0 : ¬ (0 < m1) := by omega
              have hb' : ¬ (0 < m2) := by
                intro hbb
                have hsg' : (0 : ℕ) = 1 := by simpa [ha0, hbb] using hsg
                exact absurd hsg' (by decide)
              have hb2 : m2 < 0 := by omega
              have h1 : m1 = -(m1.natAbs : ℤ) := by omega
              have h2 : m2 = -(m2.natAbs : ℤ) := by omega
              omega
            · exact absurd h hne1
            · have hb' : 0 < m2 := by
                by_contra hbb
                have hsg' : (1 : ℕ) = 0 := by simpa [h, hbb] using hsg
                exact absurd hsg' (by decide)
              have h1 : m1 = (m1.natAbs : ℤ) := by omega
              have h2 : m2 = (m2.natAbs : ℤ) := by omega
              omega
      _ = 2 * n.divisors.card * 2 := by
          have hc : ((Finset.Icc 0 1).product n.divisors).card =
              (Finset.Icc 0 1).card * n.divisors.card := Finset.card_product _ _
          rw [hc, Nat.card_Icc]
      _ = 4 * n.divisors.card := by ring
  linarith

set_option maxHeartbeats 1600000 in
theorem sparse_cubic_sixth_moment (P : Polynomial ℤ) (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 6 ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / 6) (by linarith)
  set KZc : ℝ := (KZ P : ℝ)
  set K6 : ℝ := 9 + 10 * C₀ * (4 * KZc) ^ (ε / 6)
  refine ⟨K6, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  set V : ℕ := 4 * KZ P * M ^ 3
  set W : Finset ℤ := Finset.Icc (-(V : ℤ)) (V : ℤ)
  set S : ℝ → ℂ := fun α => ∑ x ∈ A, ePZ P x α
  classical
  -- Step 1: the sixth moment as a sum over pairs
  have hI : ((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 6 : ℝ) : ℂ) =
      ∑ w ∈ A.product A, ((rfun P A (-(P.eval w.1 - P.eval w.2)) : ℕ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have h6 : ∀ α : ℝ, ((‖S α‖ ^ 6 : ℝ) : ℂ) =
        ∑ w ∈ A.product A, eZ (P.eval w.1 - P.eval w.2) α * ((‖S α‖ ^ 4 : ℝ) : ℂ) := by
      intro α
      have hp : ((‖S α‖ ^ 6 : ℝ) : ℂ) = ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((‖S α‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hp, norm_sq_sum]
      have hsum : (∑ z ∈ A.product A, ePZ P z.1 α * (starRingEnd ℂ) (ePZ P z.2 α)) =
          ∑ z ∈ A.product A, eZ (P.eval z.1 - P.eval z.2) α :=
        Finset.sum_congr rfl (fun z _ => ePZ_mul_conj P z.1 z.2 α)
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => by ring)
    rw [intervalIntegral.integral_congr (fun α _ => h6 α)]
    rw [intervalIntegral_finset_sum (A.product A)
      (fun w α => eZ (P.eval w.1 - P.eval w.2) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) (by norm_num)]
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      exact integral_eZ_mul_norm_pow_four P A (P.eval w.1 - P.eval w.2)
    · intro w _
      refine Continuous.intervalIntegrable (μ := volume) ?_ 0 1
      exact (continuous_eZ _).mul
        (Complex.continuous_ofReal.comp ((continuous_sum_ePZ P A).norm.pow 4))
  have hIr : (∫ α in (0 : ℝ)..1, ‖S α‖ ^ 6) =
      ∑ w ∈ A.product A, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) := by
    have h1 : ((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 6 : ℝ) : ℂ) =
        ((∑ w ∈ A.product A, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) : ℝ) : ℂ) := by
      rw [hI]; push_cast; rfl
    exact Complex.ofReal_inj.mp h1
  -- Step 2: split according to the value of the difference
  have hsplit : (∑ w ∈ A.product A, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) =
      (∑ w ∈ (A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = 0),
        (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) +
      (∑ w ∈ (A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 ≠ 0),
        (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (A.product A)
      (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = 0)
      (fun w => (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ))).symm
  have hzero : (∑ w ∈ (A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = 0),
        (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) ≤ (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) := by
    have h1 : ∀ w ∈ (A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = 0),
        (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) = (rfun P A 0 : ℝ) := by
      intro w hw
      have := (Finset.mem_filter.mp hw).2
      rw [this, neg_zero]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (((A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = 0)).card : ℝ) ≤
        (A.card : ℝ) ^ 2 := by
      calc (((A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = 0)).card : ℝ)
          ≤ ((A.product A).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (A.card : ℝ) * (A.card : ℝ) := by exact_mod_cast (Finset.card_product A A)
        _ = (A.card : ℝ) ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  have hnz : (∑ w ∈ (A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 ≠ 0),
        (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) ≤
      4 * C₀ * (V : ℝ) ^ (ε / 6) * (A.card : ℝ) ^ 4 := by
    set S1 := (A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 ≠ 0)
    have hmaps : ∀ w ∈ S1, P.eval w.1 - P.eval w.2 ∈ W := by
      intro w hw
      have hw' := Finset.mem_filter.mp hw
      have hq := Finset.mem_product.mp hw'.1
      have ha1 := Finset.mem_Icc.mp (hA hq.1)
      have ha2 := Finset.mem_Icc.mp (hA hq.2)
      have h1 := eval_sub_natAbs_le P hP hM1 ha1.1 ha1.2 ha2.1 ha2.2
      have hle : (P.eval w.1 - P.eval w.2).natAbs ≤ V := by
        calc (P.eval w.1 - P.eval w.2).natAbs ≤ 2 * KZ P * M ^ 3 := h1
          _ ≤ 4 * KZ P * M ^ 3 := Nat.mul_le_mul_right (M ^ 3) (by omega)
          _ = V := rfl
      have h2 : |(P.eval w.1 - P.eval w.2 : ℤ)| ≤ (V : ℤ) := by
        have h3 : ((P.eval w.1 - P.eval w.2).natAbs : ℤ) ≤ (V : ℤ) := by exact_mod_cast hle
        rwa [Int.natCast_natAbs] at h3
      rw [Finset.mem_Icc]
      have := abs_le.mp h2
      omega
    have hfib : (∑ w ∈ S1, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) =
        ∑ t ∈ W, ∑ w ∈ S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t),
          (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmaps
        (fun w : ℤ × ℤ => (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ))).symm
    rw [hfib]
    have hterm : ∀ t ∈ W, (∑ w ∈ S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t),
        (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) ≤
        4 * C₀ * (V : ℝ) ^ (ε / 6) * (rfun P A (-t) : ℝ) := by
      intro t ht
      by_cases ht0 : t = 0
      · have hemp : S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t) = ∅ := by
          ext w
          constructor
          · intro hw
            have hw' := Finset.mem_filter.mp hw
            have hwS := Finset.mem_filter.mp hw'.1
            rw [ht0] at hw'
            exact False.elim (absurd hw'.2 hwS.2)
          · intro hw
            simp at hw
        rw [hemp, Finset.sum_empty]
        positivity
      have hsum : (∑ w ∈ S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t),
          (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) =
          ((S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t)).card : ℝ) *
            (rfun P A (-t) : ℝ) := by
        have h1 : ∀ w ∈ S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t),
            (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) = (rfun P A (-t) : ℝ) := by
          intro w hw
          rw [(Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl h1]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum]
      have hc : (S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t)).card ≤
          4 * (t.natAbs.divisors).card := by
        calc (S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t)).card
            ≤ ((A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t)).card := by
              refine Finset.card_le_card ?_
              intro w hw
              have hw' := Finset.mem_filter.mp hw
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw'.1).1, hw'.2⟩
          _ ≤ 4 * (t.natAbs.divisors).card := card_pair_eval_diff_le P hP A ht0
      have htau : ((t.natAbs.divisors.card : ℕ) : ℝ) ≤ C₀ * (V : ℝ) ^ (ε / 6) := by
        have hn : 0 < t.natAbs := Int.natAbs_pos.mpr ht0
        have h1 := hC₀ t.natAbs hn
        have hnle : (t.natAbs : ℝ) ≤ (V : ℝ) := by
          have hmem := Finset.mem_Icc.mp ht
          have h2 : |(t : ℤ)| ≤ (V : ℤ) := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
          have h3 : ((t.natAbs : ℕ) : ℤ) ≤ (V : ℤ) := by rwa [Int.natCast_natAbs]
          exact_mod_cast h3
        have h3 : (t.natAbs : ℝ) ^ (ε / 6) ≤ (V : ℝ) ^ (ε / 6) :=
          Real.rpow_le_rpow (by positivity) hnle (by positivity)
        have h4 : C₀ * (t.natAbs : ℝ) ^ (ε / 6) ≤ C₀ * (V : ℝ) ^ (ε / 6) :=
          mul_le_mul_of_nonneg_left h3 hC₀pos.le
        linarith
      have hcardR : ((S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t)).card : ℝ) ≤
          4 * C₀ * (V : ℝ) ^ (ε / 6) := by
        have h4 : ((S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t)).card : ℝ) ≤
            4 * ((t.natAbs.divisors.card : ℕ) : ℝ) := by exact_mod_cast hc
        linarith
      exact mul_le_mul_of_nonneg_right hcardR (Nat.cast_nonneg _)
    calc (∑ t ∈ W, ∑ w ∈ S1.filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = t),
          (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ))
        ≤ ∑ t ∈ W, 4 * C₀ * (V : ℝ) ^ (ε / 6) * (rfun P A (-t) : ℝ) :=
          Finset.sum_le_sum (fun t ht => hterm t ht)
      _ = 4 * C₀ * (V : ℝ) ^ (ε / 6) * ∑ t ∈ W, (rfun P A (-t) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * C₀ * (V : ℝ) ^ (ε / 6) * (A.card : ℝ) ^ 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hneg : (∑ t ∈ W, (rfun P A (-t) : ℝ)) = ∑ t ∈ W, (rfun P A t : ℝ) := by
            refine Finset.sum_bij (fun t _ => -t) ?_ ?_ ?_ ?_
            · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
            · intro t₁ _ t₂ _ h; omega
            · intro t ht; refine ⟨-t, ?_, by ring⟩
              rw [Finset.mem_Icc] at ht ⊢; omega
            · intro t _; simp
          rw [hneg]
          have hsumr : (∑ t ∈ W, (rfun P A t : ℝ)) = ((A.product A).card : ℝ) ^ 2 :=
            sum_rfun_eq P A (V : ℤ) (fun z hz => by
              have := pdiff_natAbs_le P hP hM1 A hA z hz
              exact_mod_cast this)
          have hZ4 : ((A.product A).card : ℝ) ^ 2 = (A.card : ℝ) ^ 4 := by
            have hc : ((A.product A).card : ℝ) = (A.card : ℝ) * (A.card : ℝ) := by
              exact_mod_cast (Finset.card_product A A)
            rw [hc]; ring
          rw [hsumr, hZ4]
  -- Step 3: assemble
  have hbound : (∑ w ∈ A.product A, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) ≤
      (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) + 4 * C₀ * (V : ℝ) ^ (ε / 6) * (A.card : ℝ) ^ 4 := by
    rw [hsplit]; linarith [hzero, hnz]
  have hrfun0 : (rfun P A 0 : ℝ) ≤
      (9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 2 :=
    rfun_zero_bound P hP hε hC₀ hM1 A hA
  have hVcast : (V : ℝ) = (4 * KZc) * (M : ℝ) ^ 3 := by
    dsimp [V, KZc]
    push_cast
    ring
  have hV6 : (V : ℝ) ^ (ε / 6) = (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ (ε / 2) := by
    rw [hVcast, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast]
    rw [rpow_rpow_mul (M : ℝ) (by positivity)]
    congr 1
    ring
  have hMhalf : (M : ℝ) ^ (ε / 2) ≤ (M : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hM1r (by linarith)
  have hMε : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1r hε.le
  have hfin : (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) +
      4 * C₀ * (V : ℝ) ^ (ε / 6) * (A.card : ℝ) ^ 4 ≤
      K6 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
    have ha2 : (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) ≤
        (9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 4 := by
      calc (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ)
          ≤ (A.card : ℝ) ^ 2 * ((9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hrfun0 (by positivity)
        _ = (9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 4 := by ring
    have ha4 : (V : ℝ) ^ (ε / 6) ≤ (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε := by
      rw [hV6]
      exact mul_le_mul_of_nonneg_left hMhalf (by positivity)
    have ha5 : 10 * C₀ * (V : ℝ) ^ (ε / 6) ≤
        10 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left ha4 (by positivity)
    have ha6 : (9 + 10 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 4 ≤
        (9 + 10 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have ha7 : (9 + 10 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 4 ≤
        K6 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
      have hb1 : 9 * (A.card : ℝ) ^ 4 ≤ 9 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
        have : 0 ≤ (A.card : ℝ) ^ 4 := by positivity
        nlinarith
      have hb2 : 10 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 4 =
          10 * C₀ * (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring
      have hb3 : K6 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 =
          9 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 +
            10 * C₀ * (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
        dsimp [K6]; ring
      linarith
    linarith
  calc ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 6
      = ∑ w ∈ A.product A, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) := hIr
    _ ≤ (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) +
        4 * C₀ * (V : ℝ) ^ (ε / 6) * (A.card : ℝ) ^ 4 := hbound
    _ ≤ K6 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := hfin

/-- The slicing identity with the sum restricted to the values of `ldiff`. -/
lemma sum_integral_Fc_image (P : Polynomial ℤ) (A : Finset ℤ) {M : ℕ}
    (hA : A ⊆ Finset.Icc 1 (M : ℤ)) (α : ℝ) :
    ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ) =
      ∑ h ∈ ((A.product A).product (A.product A)).image ldiff,
        ∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) := by
  rw [sum_integral_Fc P A hA α]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro h hh
    rw [Finset.mem_image] at hh
    obtain ⟨z, hz, rfl⟩ := hh
    exact ldiff_mem_Icc A hA z hz
  · intro h hh hnot
    rw [integral_Fc_pow_four P A α h]
    refine Finset.sum_eq_zero (fun z hz => ?_)
    have hne : ldiff z ≠ h := by
      intro heq
      exact hnot (Finset.mem_image.mpr ⟨z, hz, heq⟩)
    simp [hne]

-- The eighth moment with the factor `|A + A - A - A|` in place of `8 M + 1`.
set_option maxHeartbeats 3200000 in
theorem hughes_wooley_cubic_diffset (P : Polynomial ℤ) (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 8 ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 *
          ((((A.product A).product (A.product A)).image ldiff).card : ℝ) := by

  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / 6) (by linarith)
  set KZc : ℝ := (KZ P : ℝ)
  set K1 : ℝ := 3 * (9 + 6 * C₀ * (4 * KZc) ^ (ε / 6)) + 8 * C₀ ^ 2 * (4 * KZc) ^ (ε / 3)
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨K1, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  set V : ℕ := 4 * KZ P * M ^ 3
  have hVnn : (0 : ℝ) ≤ (V : ℝ) := by positivity
  set S : ℝ → ℂ := fun α => ∑ x ∈ A, ePZ P x α
  set H : Finset ℤ := ((A.product A).product (A.product A)).image ldiff
  set W : Finset ℤ := Finset.Icc (-(V : ℤ)) (V : ℤ)
  -- Step 1: the slicing identity
  have hI : ((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ) : ℂ) =
      ∑ h ∈ H, ∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    have h8 : ∀ α : ℝ, ((‖S α‖ ^ 8 : ℝ) : ℂ) = ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        ∑ h ∈ H, ∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) := by
      intro α
      have h1 : ((‖S α‖ ^ 8 : ℝ) : ℂ) = ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((‖S α‖ ^ 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, sum_integral_Fc_image P A hA α]
    rw [intervalIntegral.integral_congr (fun α _ => h8 α)]
    have hmul : ∀ α : ℝ, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∑ h ∈ H, ∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
        ∑ h ∈ H, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
          (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) := by
      intro α
      exact Finset.mul_sum _ _ _
    rw [intervalIntegral.integral_congr (fun α _ => hmul α)]
    refine intervalIntegral_finset_sum H
      (fun h α => ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)))
      (by norm_num) ?_
    intro h _
    have hc1 : Continuous (fun α : ℝ => ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))) := by
      have hh : (fun α : ℝ => ∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
          fun α : ℝ => ∑ z ∈ (A.product A).product (A.product A),
            (if ldiff z = h then
              eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α else 0) := by
        ext α
        exact integral_Fc_pow_four P A α h
      refine (Complex.continuous_ofReal.comp ((continuous_sum_ePZ P A).norm.pow 4)).mul ?_
      rw [hh]
      refine continuous_fsum ((A.product A).product (A.product A))
        (fun z α => if ldiff z = h then
          eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α else 0) (fun z _ => ?_)
      by_cases hz : ldiff z = h
      · simp only [hz, ↓reduceIte]
        exact continuous_eZ _
      · simp only [hz, ↓reduceIte]
        exact continuous_const
    exact Continuous.intervalIntegrable (μ := volume) hc1 0 1
  -- Step 3: the `h = 0` slice is the linear-slice sum
  have hc2eq : ∀ l : ℤ, ((((A.product A).product (A.product A)).filter
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) => ldiff z = 0)).filter
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = l)).card = c2 P A l := by
    intro l
    unfold c2
    congr 1
    rw [Finset.filter_filter]
    refine Finset.filter_congr (fun z _ => ?_)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  have hmemW : ∀ z ∈ (A.product A).product (A.product A),
      (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) ∈ W := by
    intro z hz
    have h5 := pdiff_natAbs_le P hP hM1 A hA z hz
    have h6 : |(P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)| ≤ (V : ℤ) := by
      have h7 : (((P.eval z.1.1 - P.eval z.1.2) +
          (P.eval z.2.1 - P.eval z.2.2)).natAbs : ℤ) ≤ (V : ℤ) := by exact_mod_cast h5
      rwa [Int.natCast_natAbs] at h7
    have := abs_le.mp h6
    rw [Finset.mem_Icc]
    omega
  have hexp : ∀ α : ℝ, ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) =
      ∑ l ∈ W, (c2 P A l : ℂ) * eZ l α := by
    intro α
    rw [← intervalIntegral.integral_ofReal]
    have h1 := integral_Fc_pow_four P A α 0
    have h2 : (∫ β in (0 : ℝ)..1, ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
        ∫ β in (0 : ℝ)..1, eZ (-(0 : ℤ)) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr (fun β _ => ?_)
      rw [show (-(0 : ℤ)) = 0 by ring, eZ_zero]
      ring
    rw [h2, h1]
    have h3 : (∑ z ∈ (A.product A).product (A.product A),
        if ldiff z = 0 then
          eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α else 0) =
        ∑ z ∈ ((A.product A).product (A.product A)).filter
            (fun z : (ℤ × ℤ) × (ℤ × ℤ) => ldiff z = 0),
          eZ ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)) α := by
      rw [Finset.sum_filter]
    rw [h3]
    have h4 := sum_comp_eq_sum_fiber
      (((A.product A).product (A.product A)).filter
        (fun z : (ℤ × ℤ) × (ℤ × ℤ) => ldiff z = 0)) W
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2))
      (fun l => eZ l α) (fun z hz => hmemW z (Finset.mem_filter.mp hz).1)
    rw [h4]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hc2eq l]
  -- Step 2: each slice is bounded by the `h = 0` slice
  have hcont_inner : Continuous (fun α : ℝ => ∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4) := by
    have h1 : Continuous (fun α : ℝ => ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) := by
      have h2 : (fun α : ℝ => ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
          fun α : ℝ => ∑ l ∈ W, (c2 P A l : ℂ) * eZ l α := by
        ext α
        exact hexp α
      rw [h2]
      exact continuous_fsum W (fun l α => (c2 P A l : ℂ) * eZ l α)
        (fun l _ => continuous_const.mul (continuous_eZ l))
    have h3 : (fun α : ℝ => (((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)).re) =
        fun α : ℝ => ∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 := by
      ext α
      simp
    rw [← h3]
    exact Complex.continuous_re.comp h1
  have hinner : ∀ (h : ℤ) (α : ℝ),
      ‖∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)‖ ≤
        ∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 := by
    intro h α
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall (fun β _ => ?_)) ?_
    · have hb : ‖eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)‖ = ‖Fc P A α β‖ ^ 4 := by
        rw [norm_mul, norm_eZ, one_mul]
        have h5 : ‖((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)‖ = ‖‖Fc P A α β‖ ^ 4‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
        rw [h5, Real.norm_of_nonneg (by positivity)]
      exact le_of_eq hb
    · exact Continuous.intervalIntegrable (μ := volume) ((continuous_Fc P A α).norm.pow 4) 0 1
  have hterm : ∀ h ∈ H,
      ‖∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))‖ ≤
      ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 4 * (∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4) := by
    intro h _
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Eventually.of_forall (fun α _ => ?_)) ?_
    · have h5 : ‖((‖S α‖ ^ 4 : ℝ) : ℂ)‖ = ‖S α‖ ^ 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [norm_mul, h5]
      exact mul_le_mul_of_nonneg_left (hinner h α) (by positivity)
    · exact Continuous.intervalIntegrable (μ := volume)
        (((continuous_sum_ePZ P A).norm.pow 4).mul hcont_inner) 0 1
  set J : ℝ := ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 4 * (∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4)
  have hsum : ‖∑ h ∈ H, ∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
      (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))‖ ≤ (H.card : ℝ) * J := by
    calc ‖∑ h ∈ H, ∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
          (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))‖
        ≤ ∑ h ∈ H, ‖∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
            (∫ β in (0 : ℝ)..1, eZ (-h) β * ((‖Fc P A α β‖ ^ 4 : ℝ) : ℂ))‖ :=
          norm_sum_le H _
      _ ≤ ∑ _h ∈ H, J := Finset.sum_le_sum (fun h hh => hterm h hh)
      _ = (H.card : ℝ) * J := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmain : ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 ≤ (H.card : ℝ) * J := by
    have h1 : ‖((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ) : ℂ)‖ ≤ (H.card : ℝ) * J := by
      rw [hI]; exact hsum
    have h2 : ‖((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ) : ℂ)‖ = ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 := by
      have h3 : ‖((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ) : ℂ)‖ =
          ‖(∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 : ℝ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [h3, Real.norm_of_nonneg]
      exact intervalIntegral.integral_nonneg (by norm_num) (fun α _ => by positivity)
    linarith
  have hJc : ((J : ℝ) : ℂ) = ∑ l ∈ W, (c2 P A l : ℂ) * (rfun P A (-l) : ℂ) := by
    have h1 : ((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 4 *
        (∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4) : ℝ) : ℂ) =
        ∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) *
          ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr (fun α _ => ?_)
      push_cast
      ring
    dsimp [J]
    rw [h1]
    have h2 : (fun α : ℝ => ((‖S α‖ ^ 4 : ℝ) : ℂ) *
        ((∫ β in (0 : ℝ)..1, ‖Fc P A α β‖ ^ 4 : ℝ) : ℂ)) =
        fun α : ℝ => ∑ l ∈ W, ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((c2 P A l : ℂ) * eZ l α) := by
      ext α
      rw [hexp α, Finset.mul_sum]
    rw [h2]
    rw [intervalIntegral_finset_sum W
      (fun l α => ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((c2 P A l : ℂ) * eZ l α)) (by norm_num)]
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      have h3 : (∫ α in (0 : ℝ)..1, ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((c2 P A l : ℂ) * eZ l α)) =
          (c2 P A l : ℂ) * ∫ α in (0 : ℝ)..1, eZ l α * ((‖S α‖ ^ 4 : ℝ) : ℂ) := by
        have h4 : (fun α : ℝ => ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((c2 P A l : ℂ) * eZ l α)) =
            fun α : ℝ => (c2 P A l : ℂ) * (eZ l α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) := by
          ext α; ring
        rw [h4, intervalIntegral.integral_const_mul]
      rw [h3, integral_eZ_mul_norm_pow_four P A l]
    · intro l _
      refine Continuous.intervalIntegrable (μ := volume) ?_ 0 1
      exact (Complex.continuous_ofReal.comp ((continuous_sum_ePZ P A).norm.pow 4)).mul
        (continuous_const.mul (continuous_eZ l))
  have hJ : J = ∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ) := by
    have h1 : ((J : ℝ) : ℂ) = ((∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ) : ℝ) : ℂ) := by
      rw [hJc]
      push_cast
      rfl
    exact Complex.ofReal_inj.mp h1
  -- Step 4: bound the linear-slice sum
  have hc2z : (c2 P A 0 : ℝ) ≤ 3 * (A.card : ℝ) ^ 2 := by
    have := c2_zero_le P hP A
    exact_mod_cast this
  have hrfun0 : (rfun P A 0 : ℝ) ≤
      (9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 2 :=
    rfun_zero_bound P hP hε hC₀ hM1 A hA
  have hsplit : (∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) =
      (∑ l ∈ W.filter (fun l => l = 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) +
      (∑ l ∈ W.filter (fun l => l ≠ 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not W (fun l => l = 0)
      (fun l => (c2 P A l : ℝ) * (rfun P A (-l) : ℝ))).symm
  have hbound : (∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) ≤
      3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) +
        8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4 := by
    rw [hsplit]
    have h0 : W.filter (fun l : ℤ => l = 0) = {0} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · intro h; subst h
        refine ⟨?_, rfl⟩
        have hVint : (0 : ℤ) ≤ (V : ℤ) := Nat.cast_nonneg V
        have hW : W = Finset.Icc (-(V : ℤ)) (V : ℤ) := rfl
        rw [hW, Finset.mem_Icc]
        omega
    have hfirst : (∑ l ∈ W.filter (fun l => l = 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) ≤
        3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) := by
      rw [h0, Finset.sum_singleton]
      simp only [neg_zero]
      have h2 : 0 ≤ (rfun P A 0 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hneg : (∑ l ∈ W, (rfun P A (-l) : ℝ)) = ∑ l ∈ W, (rfun P A l : ℝ) := by
      refine Finset.sum_bij (fun l _ => -l) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Icc] at hl ⊢; omega
      · intro l₁ _ l₂ _ h; omega
      · intro l hl; refine ⟨-l, ?_, by ring⟩
        rw [Finset.mem_Icc] at hl ⊢; omega
      · intro l _; simp
    have hsumr : (∑ l ∈ W, (rfun P A l : ℝ)) = ((A.product A).card : ℝ) ^ 2 :=
      sum_rfun_eq P A (V : ℤ) (fun z hz => by
        have := pdiff_natAbs_le P hP hM1 A hA z hz
        exact_mod_cast this)
    have hZ4 : ((A.product A).card : ℝ) ^ 2 = (A.card : ℝ) ^ 4 := by
      have hc : ((A.product A).card : ℝ) = (A.card : ℝ) * (A.card : ℝ) := by
        exact_mod_cast (Finset.card_product A A)
      rw [hc]; ring
    have hsecond : (∑ l ∈ W.filter (fun l => l ≠ 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) ≤
        8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4 := by
      have h1 : (∑ l ∈ W.filter (fun l => l ≠ 0), (c2 P A l : ℝ) * (rfun P A (-l) : ℝ)) ≤
          ∑ l ∈ W.filter (fun l => l ≠ 0),
            8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (rfun P A (-l) : ℝ) := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        have hl' := Finset.mem_filter.mp hl
        have h2 := c2_le_real P hP hε hC₀ hM1 A hA hl'.2
        have h3 : 0 ≤ (rfun P A (-l) : ℝ) := Nat.cast_nonneg _
        nlinarith
      refine h1.trans ?_
      rw [← Finset.mul_sum]
      have h4 : (∑ l ∈ W.filter (fun l => l ≠ 0), (rfun P A (-l) : ℝ)) ≤
          (A.card : ℝ) ^ 4 := by
        calc (∑ l ∈ W.filter (fun l => l ≠ 0), (rfun P A (-l) : ℝ))
            ≤ ∑ l ∈ W, (rfun P A (-l) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun l _ _ => Nat.cast_nonneg _)
          _ = ∑ l ∈ W, (rfun P A l : ℝ) := hneg
          _ = ((A.product A).card : ℝ) ^ 2 := hsumr
          _ = (A.card : ℝ) ^ 4 := hZ4
      have h5 : 0 ≤ 8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) := by positivity
      nlinarith
    linarith
  -- Step 5: assemble
  have hVcast : (V : ℝ) = (4 * KZc) * (M : ℝ) ^ 3 := by
    dsimp [V, KZc]
    push_cast
    ring
  have hV6 : (V : ℝ) ^ (ε / 6) = (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ (ε / 2) := by
    rw [hVcast, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast]
    rw [rpow_rpow_mul (M : ℝ) (by positivity)]
    congr 1
    ring
  have hV3 : (V : ℝ) ^ (ε / 3) = (4 * KZc) ^ (ε / 3) * (M : ℝ) ^ ε := by
    rw [hVcast, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast]
    rw [rpow_rpow_mul (M : ℝ) (by positivity)]
    congr 1
    ring
  have hMhalf : (M : ℝ) ^ (ε / 2) ≤ (M : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hM1r (by linarith)
  have hZ : 0 ≤ (A.card : ℝ) ^ 4 := by positivity
  have hMε : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1r hε.le
  have hmid : 3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) +
      8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4 ≤
      K1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
    have ha2 : 3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) ≤
        3 * (A.card : ℝ) ^ 2 * ((9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hrfun0 (by positivity)
    have ha4 : (V : ℝ) ^ (ε / 6) ≤ (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε := by
      rw [hV6]
      exact mul_le_mul_of_nonneg_left hMhalf (by positivity)
    have ha6 : 6 * C₀ * (V : ℝ) ^ (ε / 6) ≤ 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left ha4 (by positivity)
    have ha7 : 9 + 6 * C₀ * (V : ℝ) ^ (ε / 6) ≤
        9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) := by linarith [ha6]
    have ha1 : 3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) ≤
        3 * (9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 4 := by
      calc 3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ)
          ≤ 3 * (A.card : ℝ) ^ 2 * ((9 + 6 * C₀ * (V : ℝ) ^ (ε / 6)) * (A.card : ℝ) ^ 2) := ha2
        _ ≤ 3 * (A.card : ℝ) ^ 2 * ((9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) *
            (A.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ha7 (by positivity)) (by positivity)
        _ = 3 * (9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 4 := by ring
    have ha5 : 8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4 =
        8 * C₀ ^ 2 * (4 * KZc) ^ (ε / 3) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
      rw [hV3]; ring
    have ha8 : 3 * (9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 4 ≤
        3 * (9 + 6 * C₀ * (4 * KZc) ^ (ε / 6)) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
      have hb1 : (9 : ℝ) ≤ 9 * (M : ℝ) ^ ε := by nlinarith
      have hb2 : 9 + 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) ≤
          (9 + 6 * C₀ * (4 * KZc) ^ (ε / 6)) * (M : ℝ) ^ ε := by
        have hb3 : 6 * C₀ * ((4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε) =
            6 * C₀ * (4 * KZc) ^ (ε / 6) * (M : ℝ) ^ ε := by ring
        nlinarith
      nlinarith
    rw [ha5]
    dsimp [K1]
    linarith
  calc ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 8 ≤ (H.card : ℝ) * J := hmain
    _ = (H.card : ℝ) * ∑ l ∈ W, (c2 P A l : ℝ) * (rfun P A (-l) : ℝ) := by rw [hJ]
    _ ≤ (H.card : ℝ) * (3 * (A.card : ℝ) ^ 2 * (rfun P A 0 : ℝ) +
        8 * C₀ ^ 2 * (V : ℝ) ^ (ε / 3) * (A.card : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (H.card : ℝ) * (K1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = K1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 * (H.card : ℝ) := by ring

/-- The eighth moment on the left half interval: `A ⊆ [1, M/2]` gives `I₈ ≤ C M^{5+ε}`. -/
theorem hughes_wooley_cubic_left_half (P : Polynomial ℤ) (hP : P.natDegree = 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 ((M : ℤ) / 2) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 8 ≤ C * (M : ℝ) ^ (5 + ε) := by
  obtain ⟨C, hCpos, hC⟩ := hughes_wooley_cubic P hP hε
  refine ⟨C, hCpos, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hsub : A ⊆ Finset.Icc 1 (M : ℤ) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hA hx)
    rw [Finset.mem_Icc]
    omega
  have h1 := hC M hM A hsub
  have hcard : (A.card : ℝ) ≤ (M : ℝ) / 2 := by
    have hle : A.card ≤ ((M : ℤ) / 2).toNat := by
      have hc := Finset.card_le_card hA
      have hI : (Finset.Icc (1 : ℤ) ((M : ℤ) / 2)).card = ((M : ℤ) / 2).toNat := by
        rw [Int.card_Icc]
        congr 1
        omega
      omega
    have h2 : ((M : ℤ) / 2).toNat = M / 2 := by omega
    have h3 : (A.card : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by exact_mod_cast (hle.trans_eq h2)
    have h4 : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
      have hn : 2 * (M / 2) ≤ M := by omega
      have hr : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn
      linarith
    linarith
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hpow : (A.card : ℝ) ^ 4 ≤ ((M : ℝ) / 2) ^ 4 := by
    have hnn : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    exact pow_le_pow_left₀ hnn hcard 4
  have hmain : (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4 ≤ (M : ℝ) ^ (5 + ε) := by
    have h2 : (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4 ≤ (M : ℝ) ^ (1 + ε) * ((M : ℝ) / 2) ^ 4 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h3 : (M : ℝ) ^ (1 + ε) * ((M : ℝ) / 2) ^ 4 ≤ (M : ℝ) ^ (1 + ε) * (M : ℝ) ^ 4 := by
      have h4 : ((M : ℝ) / 2) ^ 4 ≤ (M : ℝ) ^ 4 := by
        have : (M : ℝ) / 2 ≤ (M : ℝ) := by linarith
        exact pow_le_pow_left₀ (by linarith) this 4
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have h5 : (M : ℝ) ^ (1 + ε) * (M : ℝ) ^ 4 = (M : ℝ) ^ (5 + ε) := by
      rw [← Real.rpow_natCast (M : ℝ) 4]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (M : ℝ))]
      congr 1
      ring
    linarith
  calc ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 8
      ≤ C * (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4 := h1
    _ ≤ C * (M : ℝ) ^ (5 + ε) := by
        have : C * (M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4 =
            C * ((M : ℝ) ^ (1 + ε) * (A.card : ℝ) ^ 4) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hmain hCpos.le

/-! ### Coefficient size and an `eval` bound for polynomials of arbitrary degree. -/

/-- The sum of the absolute values of the coefficients. -/
noncomputable def Kgen (P : Polynomial ℤ) : ℕ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs

lemma eval_natAbs_le_gen (P : Polynomial ℤ) {N : ℕ} (hN : 1 ≤ N) {t : ℤ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ (N : ℤ)) :
    (P.eval t).natAbs ≤ Kgen P * N ^ P.natDegree := by
  have heval : P.eval t = ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i := by
    rw [Polynomial.eval_eq_sum_range]
  rw [heval]
  have h1 : (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i).natAbs ≤
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i * t ^ i).natAbs := by
    have habs : |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i| ≤
        ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * t ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    have hcast : ((∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i).natAbs : ℤ) =
        |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i| := Int.natCast_natAbs _
    have hcast2 : ∀ i : ℕ, ((P.coeff i * t ^ i).natAbs : ℤ) = |P.coeff i * t ^ i| :=
      fun i => Int.natCast_natAbs _
    have h2 : ((∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i).natAbs : ℤ) ≤
        ((∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i * t ^ i).natAbs : ℕ) : ℤ) := by
      rw [hcast, Nat.cast_sum]
      refine habs.trans ?_
      rw [Finset.sum_congr rfl (fun i _ => (hcast2 i).symm)]
    exact_mod_cast h2
  refine h1.trans ?_
  have h2 : ∀ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i * t ^ i).natAbs ≤ (P.coeff i).natAbs * (N : ℕ) ^ P.natDegree := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Int.natAbs_mul]
    have hti : (t ^ i).natAbs ≤ (N : ℕ) ^ P.natDegree := by
      have htn : (t ^ i).natAbs = t.natAbs ^ i := by
        rw [← Int.natAbs_pow]
      rw [htn]
      have htN : t.natAbs ≤ N := by
        have h3 : |t| ≤ (N : ℤ) := abs_le.mpr ⟨by linarith, ht2⟩
        have h4 : (t.natAbs : ℤ) ≤ (N : ℤ) := by rw [Int.natCast_natAbs]; exact h3
        exact_mod_cast h4
      calc t.natAbs ^ i ≤ N ^ i := Nat.pow_le_pow_left htN i
        _ ≤ N ^ P.natDegree := Nat.pow_le_pow_right hN (by omega)
    exact Nat.mul_le_mul_left _ hti
  calc ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i * t ^ i).natAbs
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs * (N : ℕ) ^ P.natDegree :=
        Finset.sum_le_sum h2
    _ = (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs) * (N : ℕ) ^ P.natDegree := by
        rw [← Finset.sum_mul]
    _ = Kgen P * N ^ P.natDegree := rfl

lemma eval_sub_natAbs_le_gen (P : Polynomial ℤ) {N : ℕ} (hN : 1 ≤ N) {t s : ℤ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ (N : ℤ)) (hs1 : 1 ≤ s) (hs2 : s ≤ (N : ℤ)) :
    (P.eval t - P.eval s).natAbs ≤ 2 * Kgen P * N ^ P.natDegree := by
  have h1 := eval_natAbs_le_gen P hN ht1 ht2
  have h2 := eval_natAbs_le_gen P hN hs1 hs2
  have h3 := Int.natAbs_sub_le (P.eval t) (P.eval s)
  calc (P.eval t - P.eval s).natAbs ≤ (P.eval t).natAbs + (P.eval s).natAbs := h3
    _ ≤ Kgen P * N ^ P.natDegree + Kgen P * N ^ P.natDegree := Nat.add_le_add h1 h2
    _ = 2 * Kgen P * N ^ P.natDegree := by ring

/-! ### The pair-difference fibre for polynomials of arbitrary degree. -/

/-- The count of ordered pairs of `A` with a prescribed difference of `P`-values. -/
noncomputable def rhoG (P : Polynomial ℤ) (A : Finset ℤ) (T : ℤ) : ℕ :=
  ((A.product A).filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = T)).card

lemma rhoG_zero_le (P : Polynomial ℤ) (hP : 0 < P.natDegree) (A : Finset ℤ) :
    rhoG P A 0 ≤ P.natDegree * A.card := by
  classical
  set S := (A.product A).filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = 0)
  -- fibre over the first coordinate
  have hmaps : ∀ z ∈ S, z.1 ∈ A := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    exact (Finset.mem_product.mp hz'.1).1
  have h1 : S.card = ∑ x ∈ A, (S.filter (fun z : ℤ × ℤ => z.1 = x)).card := by
    have hsum : (∑ z ∈ S, (1 : ℕ)) = ∑ x ∈ A, ∑ z ∈ S.filter (fun z : ℤ × ℤ => z.1 = x), (1 : ℕ) :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))).symm
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have h2 : ∀ x ∈ A, (S.filter (fun z : ℤ × ℤ => z.1 = x)).card ≤ P.natDegree := by
    intro x _
    set Sx := S.filter (fun z : ℤ × ℤ => z.1 = x)
    set Q : ℤ[X] := P - C (P.eval x)
    have hQ0 : Q ≠ 0 := by
      intro h0
      have hc : Q.coeff P.natDegree = P.coeff P.natDegree := by
        simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C]
        have hne : P.natDegree ≠ 0 := by omega
        rw [if_neg hne]
        ring
      have hz : Q.coeff P.natDegree = 0 := by rw [h0]; simp
      have hP0 : P ≠ 0 := by
        intro hP0
        rw [hP0] at hP
        simp at hP
      have hlead : P.coeff P.natDegree ≠ 0 := by
        rw [Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hP0
      exact hlead (hc.symm.trans hz)
    have hsub : (Sx.image Prod.snd).val ⊆ Q.roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hz1 := Finset.mem_filter.mp hz
      have hz2 := Finset.mem_filter.mp hz1.1
      rw [Polynomial.mem_roots hQ0]
      have hq : Q.eval z.2 = 0 := by
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_C]
        have hxe : P.eval z.1 = P.eval x := by rw [hz1.2]
        linarith [hz2.2, hxe]
      exact hq
    have hinj : Set.InjOn Prod.snd (Sx : Set (ℤ × ℤ)) := by
      intro a ha b hb hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      exact Prod.ext (by rw [ha'.2, hb'.2]) hab
    calc Sx.card = (Sx.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q.natDegree := Polynomial.card_le_degree_of_subset_roots hsub
      _ ≤ max P.natDegree (C (P.eval x)).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ P.natDegree := by rw [Polynomial.natDegree_C]; omega
  calc rhoG P A 0 = S.card := rfl
    _ = ∑ x ∈ A, (S.filter (fun z : ℤ × ℤ => z.1 = x)).card := h1
    _ ≤ ∑ _x ∈ A, P.natDegree := Finset.sum_le_sum h2
    _ = A.card * P.natDegree := by simp
    _ = P.natDegree * A.card := by ring

lemma rhoG_le_tau (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) (A : Finset ℤ)
    {T : ℤ} (hT : T ≠ 0) :
    rhoG P A T ≤ 2 * (P.natDegree - 1) * (T.natAbs.divisors).card := by
  classical
  set S := (A.product A).filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = T)
  set n := T.natAbs
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr hT
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0] at hP
    simp at hP
  have hk0 : P.natDegree ≠ 0 := by omega
  -- Step 1: fibre over the difference `m = x - y`
  have hmaps : ∀ z ∈ S, z.1 - z.2 ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro z hz
    have hmem := Finset.mem_filter.mp hz
    have hdvd : (z.1 - z.2) ∣ T := by
      have h1 := Polynomial.sub_dvd_eval_sub z.1 z.2 P
      rwa [hmem.2] at h1
    have hle : (z.1 - z.2).natAbs ≤ n := Nat.le_of_dvd (Int.natAbs_pos.mpr hT)
      (Int.natAbs_dvd_natAbs.mpr hdvd)
    have h2 : |(z.1 - z.2 : ℤ)| ≤ (n : ℤ) := by
      have h3 : ((z.1 - z.2).natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle
      rwa [Int.natCast_natAbs] at h3
    rw [Finset.mem_Icc]
    have := abs_le.mp h2
    omega
  have h1 : S.card = ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card := by
    have hsum : (∑ z ∈ S, (1 : ℕ)) = ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ∑ z ∈ S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m), (1 : ℕ) :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))).symm
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact hsum
  -- Step 2: each fibre has at most `natDegree - 1` elements
  have h2 : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card ≤ P.natDegree - 1 := by
    intro m _
    by_cases hm : m = 0
    · subst hm
      have hemp : S.filter (fun z : ℤ × ℤ => z.1 - z.2 = 0) = ∅ := by
        ext z
        constructor
        · intro hz
          have hmem := Finset.mem_filter.mp hz
          have hS := Finset.mem_filter.mp hmem.1
          have hz12 : z.1 = z.2 := by linarith [hmem.2]
          have hz' : P.eval z.1 - P.eval z.2 = 0 := by rw [hz12]; ring
          exact False.elim (absurd (by linarith [hS.2, hz'] : T = 0) hT)
        · intro hz
          simp at hz
      rw [hemp, Finset.card_empty]
      omega
    · set Sm := S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)
      set Q : ℤ[X] := P.comp (X + C m) - (P + C T)
      have hQ0 : Q ≠ 0 := by
        intro hQ
        have hstep : ∀ y : ℤ, P.eval (y + m) - P.eval y = T := by
          intro y
          have h := congrArg (fun q : ℤ[X] => q.eval y) hQ
          have h' : P.eval (y + m) - (P.eval y + T) = 0 := by
            simpa [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X] using h
          linarith
        have hind : ∀ j : ℕ, P.eval ((j : ℤ) * m) - P.eval 0 = (j : ℤ) * T := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            have h1 := hstep ((j : ℤ) * m)
            have h2 : ((j : ℤ) + 1) * m = (j : ℤ) * m + m := by ring
            rw [Nat.cast_succ, h2]
            linarith
        set R : ℤ[X] := P.comp (C m * X) - C (P.eval 0) - C T * X
        have hR0 : R ≠ 0 := by
          intro hR
          have hz : R.coeff P.natDegree = 0 := by rw [hR]; simp
          have hc : R.coeff P.natDegree = (P.comp (C m * X)).coeff P.natDegree := by
            simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C]
            have hne : P.natDegree ≠ 0 := hk0
            rw [if_neg hne]
            have hne1 : P.natDegree ≠ 1 := by omega
            rw [Polynomial.coeff_C_mul_X]
            split_ifs with h
            · exfalso; omega
            · ring
          have hlead : (P.comp (C m * X)).coeff P.natDegree ≠ 0 := by
            have hnd : (P.comp (C m * X)).natDegree = P.natDegree := by
              rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X m hm, mul_one]
            have hlc : (P.comp (C m * X)).leadingCoeff = P.leadingCoeff * m ^ P.natDegree := by
              rw [Polynomial.leadingCoeff_comp (by
                rw [Polynomial.natDegree_C_mul_X m hm]; norm_num),
                Polynomial.leadingCoeff_C_mul_X]
            have hne : (P.comp (C m * X)).leadingCoeff ≠ 0 := by
              rw [hlc]
              exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) (pow_ne_zero _ hm)
            have hcoe : (P.comp (C m * X)).coeff (P.comp (C m * X)).natDegree =
                (P.comp (C m * X)).leadingCoeff := Polynomial.coeff_natDegree
            rw [hnd] at hcoe
            rw [hcoe]
            exact hne
          exact hlead (hc.symm.trans hz)
        have hRroots : ∀ j : ℕ, R.eval (j : ℤ) = 0 := by
          intro j
          have h := hind j
          have h' : P.eval (m * (j : ℤ)) - P.eval 0 - T * (j : ℤ) = 0 := by
            rw [mul_comm m (j : ℤ), mul_comm T (j : ℤ)]
            linear_combination h
          simpa [R, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X] using h'
        have hsub : ((Finset.range (R.natDegree + 1)).image (fun j : ℕ => (j : ℤ))).val ⊆
            R.roots := by
          intro y hy
          rw [Finset.mem_val, Finset.mem_image] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          rw [Polynomial.mem_roots hR0]
          exact hRroots j
        have hcard := Polynomial.card_le_degree_of_subset_roots (p := R) hsub
        have hcard2 : ((Finset.range (R.natDegree + 1)).image (fun j : ℕ => (j : ℤ))).card =
            R.natDegree + 1 := by
          rw [Finset.card_image_of_injective _ (fun a b hab => by exact_mod_cast hab)]
          simp
        omega
      have hsub : (Sm.image Prod.snd).val ⊆ Q.roots := by
        intro y hy
        rw [Finset.mem_val, Finset.mem_image] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hz1 := Finset.mem_filter.mp hz
        have hz2 := Finset.mem_filter.mp hz1.1
        rw [Polynomial.mem_roots hQ0]
        have hq : Q.eval z.2 = 0 := by
          have hz1' : z.1 = z.2 + m := by linarith [hz1.2]
          have hz2' : P.eval (z.2 + m) - P.eval z.2 = T := by
            rw [← hz1']; exact hz2.2
          have h' : P.eval (z.2 + m) - (P.eval z.2 + T) = 0 := by linarith
          simpa [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X] using h'
        exact hq
      have hinj : Set.InjOn Prod.snd (Sm : Set (ℤ × ℤ)) := by
        intro a ha b hb hab
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        exact Prod.ext (by linarith [ha'.2, hb'.2, hab]) hab
      have hdeg : Q.natDegree ≤ P.natDegree - 1 := by
        have hcoeff : ∀ i ≥ P.natDegree, Q.coeff i = 0 := by
          intro i hi
          have hA : (P.comp (X + C m)).coeff i =
              (if i = P.natDegree then P.leadingCoeff else 0) := by
            by_cases hik : i = P.natDegree
            · subst hik
              have hnd : (P.comp (X + C m)).natDegree = P.natDegree := by
                rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
              have hlc : (P.comp (X + C m)).leadingCoeff = P.leadingCoeff := by
                rw [Polynomial.leadingCoeff_comp (by
                  rw [Polynomial.natDegree_X_add_C]; norm_num),
                  Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
              have hcoe : (P.comp (X + C m)).coeff (P.comp (X + C m)).natDegree =
                  (P.comp (X + C m)).leadingCoeff := Polynomial.coeff_natDegree
              rw [hnd] at hcoe
              rw [hcoe, hlc, if_pos rfl]
            · have hlt : (P.comp (X + C m)).natDegree < i := by
                rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
                omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, if_neg hik]
          have hB : (P + C T).coeff i = (if i = P.natDegree then P.leadingCoeff else 0) := by
            by_cases hik : i = P.natDegree
            · subst hik
              rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg hk0, add_zero,
                Polynomial.coeff_natDegree, if_pos rfl]
            · have hlt : (P + C T).natDegree < i := by
                have hle : (P + C T).natDegree ≤ max P.natDegree (C T).natDegree :=
                  Polynomial.natDegree_add_le _ _
                rw [Polynomial.natDegree_C] at hle
                omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, if_neg hik]
          have hQcoeff : Q.coeff i = (P.comp (X + C m)).coeff i - (P + C T).coeff i := by
            simp only [Q, Polynomial.coeff_sub]
          rw [hQcoeff, hA, hB, sub_self]
        by_contra hgt
        have hge : Q.natDegree ≥ P.natDegree := by omega
        have hne : Q.coeff Q.natDegree ≠ 0 := by
          rw [Polynomial.coeff_natDegree]
          exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
        exact hne (hcoeff Q.natDegree hge)
      calc Sm.card = (Sm.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Q.natDegree := Polynomial.card_le_degree_of_subset_roots hsub
        _ ≤ P.natDegree - 1 := hdeg
  -- Step 3: only the divisors of `T` contribute
  have h3 : (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card) ≤
      2 * (P.natDegree - 1) * n.divisors.card := by
    set I := Finset.Icc (-(n : ℤ)) (n : ℤ)
    have hsub : ∀ m ∈ I, m ∉ I.filter (fun m : ℤ => m ∣ T) →
        (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card = 0 := by
      intro m hm hnot
      rw [Finset.card_eq_zero]
      ext z
      constructor
      · intro hz
        have hmem := Finset.mem_filter.mp hz
        have hS := Finset.mem_filter.mp hmem.1
        have hdvd : (z.1 - z.2) ∣ T := by
          have h1 := Polynomial.sub_dvd_eval_sub z.1 z.2 P
          rwa [hS.2] at h1
        rw [hmem.2] at hdvd
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hdvd⟩))
      · intro hz
        simp at hz
    have hs : (∑ m ∈ I, (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card) =
        ∑ m ∈ I.filter (fun m : ℤ => m ∣ T), (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card :=
      (Finset.sum_subset (Finset.filter_subset _ _) (fun m hm hnot => hsub m hm hnot)).symm
    rw [hs]
    calc (∑ m ∈ I.filter (fun m : ℤ => m ∣ T), (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card)
        ≤ ∑ m ∈ I.filter (fun m : ℤ => m ∣ T), (P.natDegree - 1) :=
          Finset.sum_le_sum (fun m hm => h2 m (Finset.mem_filter.mp hm).1)
      _ = ((I.filter (fun m : ℤ => m ∣ T)).card : ℕ) * (P.natDegree - 1) := by simp
      _ ≤ ((Finset.Icc 0 1).product n.divisors).card * (P.natDegree - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          refine Finset.card_le_card_of_injOn (s := I.filter (fun m : ℤ => m ∣ T))
            (t := (Finset.Icc 0 1).product n.divisors)
            (fun m => (if 0 < m then (1 : ℕ) else 0, m.natAbs)) ?_ ?_
          · intro m hm
            have hm' := Finset.mem_filter.mp hm
            refine Finset.mem_product.mpr ⟨?_, ?_⟩
            · show (if 0 < m then (1 : ℕ) else 0) ∈ Finset.Icc 0 1
              refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> (split_ifs <;> omega)
            · have hd : m.natAbs ∣ n := Int.natAbs_dvd_natAbs.mpr hm'.2
              exact Nat.mem_divisors.mpr ⟨hd, hn0⟩
          · intro m1 hm1 m2 hm2 heq
            have hsg : (if 0 < m1 then (1 : ℕ) else 0) = (if 0 < m2 then 1 else 0) :=
              congrArg Prod.fst heq
            have habs : m1.natAbs = m2.natAbs := congrArg Prod.snd heq
            have hne1 : m1 ≠ 0 := by
              intro h0
              have hm1' := Finset.mem_filter.mp hm1
              rw [h0] at hm1'
              exact absurd (zero_dvd_iff.mp hm1'.2) hT
            have hne2 : m2 ≠ 0 := by
              intro h0
              have hm2' := Finset.mem_filter.mp hm2
              rw [h0] at hm2'
              exact absurd (zero_dvd_iff.mp hm2'.2) hT
            rcases lt_trichotomy m1 0 with h | h | h
            · have ha0 : ¬ (0 < m1) := by omega
              have hb' : ¬ (0 < m2) := by
                intro hbb
                have hsg' : (0 : ℕ) = 1 := by simpa [ha0, hbb] using hsg
                exact absurd hsg' (by decide)
              have hb2 : m2 < 0 := by omega
              have h1 : m1 = -(m1.natAbs : ℤ) := by omega
              have h2 : m2 = -(m2.natAbs : ℤ) := by omega
              omega
            · exact absurd h hne1
            · have hb' : 0 < m2 := by
                by_contra hbb
                have hsg' : (1 : ℕ) = 0 := by simpa [h, hbb] using hsg
                exact absurd hsg' (by decide)
              have h1 : m1 = (m1.natAbs : ℤ) := by omega
              have h2 : m2 = (m2.natAbs : ℤ) := by omega
              omega
      _ = 2 * n.divisors.card * (P.natDegree - 1) := by
          have hc : ((Finset.Icc 0 1).product n.divisors).card =
              (Finset.Icc 0 1).card * n.divisors.card := Finset.card_product _ _
          rw [hc, Nat.card_Icc]
      _ = 2 * (P.natDegree - 1) * n.divisors.card := by ring
  calc rhoG P A T = S.card := rfl
    _ = ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (S.filter (fun z : ℤ × ℤ => z.1 - z.2 = m)).card := h1
    _ ≤ 2 * (P.natDegree - 1) * n.divisors.card := h3

/-- `rfun P A 0` as the convolution of the pair-difference function. -/
lemma rfun_zero_eq_sum_rhoG (P : Polynomial ℤ) (A : Finset ℤ) {M : ℕ} (hM : 1 ≤ M)
    (hA : A ⊆ Finset.Icc 1 (M : ℤ)) :
    rfun P A 0 = ∑ T ∈ Finset.Icc
        (-((2 * Kgen P * M ^ P.natDegree : ℕ) : ℤ))
        ((2 * Kgen P * M ^ P.natDegree : ℕ) : ℤ), rhoG P A T * rhoG P A (-T) := by
  classical
  set V : ℕ := 2 * Kgen P * M ^ P.natDegree
  set B := A.product A
  set S0 := (B.product B).filter
    (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
      (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = 0)
  have hS0 : rfun P A 0 = S0.card := rfl
  have hmaps : ∀ z ∈ S0, P.eval z.1.1 - P.eval z.1.2 ∈ Finset.Icc (-(V : ℤ)) (V : ℤ) := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hq := Finset.mem_product.mp hz'.1
    have hq1 := Finset.mem_product.mp hq.1
    have ha1 := Finset.mem_Icc.mp (hA hq1.1)
    have ha2 := Finset.mem_Icc.mp (hA hq1.2)
    have h1 := eval_sub_natAbs_le_gen P hM ha1.1 ha1.2 ha2.1 ha2.2
    have h2 : |(P.eval z.1.1 - P.eval z.1.2 : ℤ)| ≤ (V : ℤ) := by
      have h3 : ((P.eval z.1.1 - P.eval z.1.2).natAbs : ℤ) ≤ (V : ℤ) := by
        have : V = 2 * Kgen P * M ^ P.natDegree := rfl
        exact_mod_cast h1
      rwa [Int.natCast_natAbs] at h3
    rw [Finset.mem_Icc]
    have := abs_le.mp h2
    omega
  have hfiber : ∀ T ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
      (S0.filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) => P.eval z.1.1 - P.eval z.1.2 = T)).card =
        rhoG P A T * rhoG P A (-T) := by
    intro T _
    have heq : S0.filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) => P.eval z.1.1 - P.eval z.1.2 = T) =
        (B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = T)).product
          (B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = -T)) := by
      ext z
      constructor
      · intro hz
        have hz1 := Finset.mem_filter.mp hz
        have hz2 := Finset.mem_filter.mp hz1.1
        have hq := Finset.mem_product.mp hz2.1
        have hq1 := Finset.mem_product.mp hq.1
        have hq2 := Finset.mem_product.mp hq.2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hq1.1, hq1.2⟩, hz1.2⟩, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨hq2.1, hq2.2⟩, by linarith [hz2.2]⟩
      · intro hz
        have hq := Finset.mem_product.mp hz
        have h1 := Finset.mem_filter.mp hq.1
        have h2 := Finset.mem_filter.mp hq.2
        have hq1 := Finset.mem_product.mp h1.1
        have hq2 := Finset.mem_product.mp h2.1
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hq1.1, hq1.2⟩, Finset.mem_product.mpr ⟨hq2.1, hq2.2⟩⟩, ?_⟩, h1.2⟩
        linarith [h1.2, h2.2]
    rw [heq]
    exact (Finset.card_product _ _).trans rfl
  have hsum : S0.card = ∑ T ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
      (S0.filter (fun z : (ℤ × ℤ) × (ℤ × ℤ) => P.eval z.1.1 - P.eval z.1.2 = T)).card := by
    have h := (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))).symm
    simpa using h
  rw [hS0, hsum]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  rw [hfiber T hT]

lemma rhoG_neg (P : Polynomial ℤ) (A : Finset ℤ) (T : ℤ) :
    rhoG P A (-T) = rhoG P A T := by
  classical
  have h : (A.product A).filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = -T) =
      ((A.product A).filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = T)).image
        (fun z : ℤ × ℤ => (z.2, z.1)) := by
    ext z
    constructor
    · intro hz
      have hz' := Finset.mem_filter.mp hz
      have hq := Finset.mem_product.mp hz'.1
      refine Finset.mem_image.mpr ⟨(z.2, z.1), ?_, Prod.ext rfl rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hq.2, hq.1⟩, by linarith [hz'.2]⟩
    · intro hz
      rw [Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      have hw' := Finset.mem_filter.mp hw
      have hq := Finset.mem_product.mp hw'.1
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_product.mpr ⟨hq.2, hq.1⟩, by linarith [hw'.2]⟩
  rw [rhoG, rhoG, h, Finset.card_image_of_injective]
  intro a b hab
  exact Prod.ext (congrArg Prod.snd hab) (congrArg Prod.fst hab)

/-- The fourth-moment fibre at zero for polynomials of arbitrary degree. -/
lemma rfun_zero_bound_gen (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) {ε : ℝ} (hε : 0 < ε)
    {C₀ : ℝ} (hC₀ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ (ε / P.natDegree))
    {M : ℕ} (hM : 1 ≤ M) (A : Finset ℤ) (hA : A ⊆ Finset.Icc 1 (M : ℤ)) :
    (rfun P A 0 : ℝ) ≤
      ((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
        ((2 * Kgen P * M ^ P.natDegree : ℕ) : ℝ) ^ (ε / P.natDegree)) * (A.card : ℝ) ^ 2 := by
  classical
  set V : ℕ := 2 * Kgen P * M ^ P.natDegree
  have hVeq : V = 2 * Kgen P * M ^ P.natDegree := rfl
  have hconv := rfun_zero_eq_sum_rhoG P A hM hA
  -- the sum of `rhoG` over the range is `|A|²`
  have hmaps : ∀ z ∈ A.product A, P.eval z.1 - P.eval z.2 ∈ Finset.Icc (-(V : ℤ)) (V : ℤ) := by
    intro z hz
    have hq := Finset.mem_product.mp hz
    have ha1 := Finset.mem_Icc.mp (hA hq.1)
    have ha2 := Finset.mem_Icc.mp (hA hq.2)
    have h1 := eval_sub_natAbs_le_gen P hM ha1.1 ha1.2 ha2.1 ha2.2
    have h2 : |(P.eval z.1 - P.eval z.2 : ℤ)| ≤ (V : ℤ) := by
      have h3 : ((P.eval z.1 - P.eval z.2).natAbs : ℤ) ≤ (V : ℤ) := by
        rw [hVeq]; exact_mod_cast h1
      rwa [Int.natCast_natAbs] at h3
    rw [Finset.mem_Icc]
    have := abs_le.mp h2
    omega
  have hsumrho : (∑ T ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), (rhoG P A T : ℝ)) = (A.card : ℝ) ^ 2 := by
    have hsum : (∑ z ∈ A.product A, (1 : ℝ)) =
        ∑ T ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
          (((A.product A).filter
            (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = T)).card : ℝ) := by
      have h := (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℝ))).symm
      simpa using h
    have hl : (∑ z ∈ A.product A, (1 : ℝ)) = ((A.product A).card : ℝ) := by simp
    rw [hl] at hsum
    have hcard : ((A.product A).card : ℝ) = (A.card : ℝ) * (A.card : ℝ) := by
      exact_mod_cast (Finset.card_product A A)
    simp only [rhoG]
    rw [← hsum, hcard]
    ring
  -- split off `T = 0`
  have hsplit : (∑ T ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), (rhoG P A T : ℝ) * (rhoG P A (-T) : ℝ)) =
      (rhoG P A 0 : ℝ) * (rhoG P A 0 : ℝ) +
      ∑ T ∈ (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T ≠ 0),
        (rhoG P A T : ℝ) * (rhoG P A (-T) : ℝ) := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(V : ℤ)) (V : ℤ) := by
      rw [Finset.mem_Icc]; omega
    have hsplit' := Finset.sum_filter_add_sum_filter_not
      (Finset.Icc (-(V : ℤ)) (V : ℤ)) (fun T : ℤ => T = 0)
      (fun T => (rhoG P A T : ℝ) * (rhoG P A (-T) : ℝ))
    have hsingle : (∑ T ∈ (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T = 0),
        (rhoG P A T : ℝ) * (rhoG P A (-T) : ℝ)) = (rhoG P A 0 : ℝ) * (rhoG P A 0 : ℝ) := by
      have hfil : (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T = 0) = {0} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro h; subst h; exact ⟨h0, rfl⟩
      rw [hfil, Finset.sum_singleton]
      simp
    rw [← hsingle, hsplit']
  have hC₀nn : 0 ≤ C₀ := by
    have h := hC₀ 1 (by norm_num)
    have h1 : ((1 : ℕ).divisors.card : ℝ) = 1 := by simp
    rw [h1] at h
    have h2 : (0 : ℝ) ≤ (1 : ℕ) ^ (ε / P.natDegree) := by positivity
    nlinarith
  have hne : ∀ T ∈ (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T ≠ 0),
      (rhoG P A T : ℝ) ≤ 2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ (ε / P.natDegree) := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    have hT0 : T ≠ 0 := hT'.2
    have hpos : 0 < T.natAbs := Int.natAbs_pos.mpr hT0
    have h1 := hC₀ T.natAbs hpos
    have hle : (T.natAbs : ℝ) ≤ (V : ℝ) := by
      have hmem := Finset.mem_Icc.mp hT'.1
      have h2 : |(T : ℤ)| ≤ (V : ℤ) := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
      have h3 : ((T.natAbs : ℕ) : ℤ) ≤ (V : ℤ) := by rwa [Int.natCast_natAbs]
      exact_mod_cast h3
    have h3 : (T.natAbs : ℝ) ^ (ε / P.natDegree) ≤ (V : ℝ) ^ (ε / P.natDegree) :=
      Real.rpow_le_rpow (by positivity) hle (by positivity)
    have h4 : (rhoG P A T : ℝ) ≤ 2 * (P.natDegree : ℝ) * ((T.natAbs.divisors.card : ℕ) : ℝ) := by
      have h5 := rhoG_le_tau P hP A hT0
      have hcast : ((2 * (P.natDegree - 1) * (T.natAbs.divisors.card) : ℕ) : ℝ) =
          2 * ((P.natDegree - 1 : ℕ) : ℝ) * ((T.natAbs.divisors.card : ℕ) : ℝ) := by push_cast; ring
      have h6 : (rhoG P A T : ℝ) ≤
          ((2 * (P.natDegree - 1) * (T.natAbs.divisors.card) : ℕ) : ℝ) := by exact_mod_cast h5
      rw [hcast] at h6
      have hk : ((P.natDegree - 1 : ℕ) : ℝ) ≤ (P.natDegree : ℝ) := by
        have : P.natDegree - 1 ≤ P.natDegree := Nat.sub_le _ _
        exact_mod_cast this
      have h7 : 0 ≤ ((T.natAbs.divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
      have h8 : 2 * ((P.natDegree - 1 : ℕ) : ℝ) ≤ 2 * (P.natDegree : ℝ) := by linarith
      have h9 := mul_le_mul_of_nonneg_right h8 h7
      linarith
    calc (rhoG P A T : ℝ) ≤ 2 * (P.natDegree : ℝ) * ((T.natAbs.divisors.card : ℕ) : ℝ) := h4
      _ ≤ 2 * (P.natDegree : ℝ) * (C₀ * (T.natAbs : ℝ) ^ (ε / P.natDegree)) := by
          have hk0' : 0 ≤ 2 * (P.natDegree : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left h1 hk0'
      _ ≤ 2 * (P.natDegree : ℝ) * (C₀ * (V : ℝ) ^ (ε / P.natDegree)) := by
          have hk0' : 0 ≤ 2 * (P.natDegree : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₀nn) hk0'
      _ = 2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ (ε / P.natDegree) := by ring
  have hr0 : (rhoG P A 0 : ℝ) ≤ (P.natDegree : ℝ) * (A.card : ℝ) := by
    have h1 := rhoG_zero_le P (by omega) A
    have h2 : (rhoG P A 0 : ℝ) ≤ ((P.natDegree * A.card : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_mul] at h2
  have hmain : (∑ T ∈ (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T ≠ 0),
      (rhoG P A T : ℝ) * (rhoG P A (-T) : ℝ)) ≤
      2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ (ε / P.natDegree) * (A.card : ℝ) ^ 2 := by
    have h1 : (∑ T ∈ (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T ≠ 0),
        (rhoG P A T : ℝ) * (rhoG P A (-T) : ℝ)) ≤
        ∑ T ∈ (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T ≠ 0),
          2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ (ε / P.natDegree) * (rhoG P A T : ℝ) := by
      refine Finset.sum_le_sum (fun T hT => ?_)
      have h2 := hne T hT
      have h3 : (rhoG P A (-T) : ℝ) = (rhoG P A T : ℝ) := by rw [rhoG_neg]
      have h4 : 0 ≤ (rhoG P A T : ℝ) := Nat.cast_nonneg _
      rw [h3]
      nlinarith
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    have h5 : (∑ T ∈ (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T ≠ 0),
        (rhoG P A T : ℝ)) ≤ (A.card : ℝ) ^ 2 := by
      calc (∑ T ∈ (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T ≠ 0), (rhoG P A T : ℝ))
          ≤ ∑ T ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), (rhoG P A T : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun T _ _ => Nat.cast_nonneg _)
        _ = (A.card : ℝ) ^ 2 := hsumrho
    have h6 : 0 ≤ 2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ (ε / P.natDegree) := by positivity
    nlinarith
  have hfinal : (rfun P A 0 : ℝ) =
      (rhoG P A 0 : ℝ) * (rhoG P A 0 : ℝ) +
      ∑ T ∈ (Finset.Icc (-(V : ℤ)) (V : ℤ)).filter (fun T : ℤ => T ≠ 0),
        (rhoG P A T : ℝ) * (rhoG P A (-T) : ℝ) := by
    have h1 : (rfun P A 0 : ℝ) =
        ∑ T ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), (rhoG P A T : ℝ) * (rhoG P A (-T) : ℝ) := by
      rw [hconv]
      push_cast
      rfl
    rw [h1, hsplit]
  rw [hfinal]
  have hr0sq : (rhoG P A 0 : ℝ) * (rhoG P A 0 : ℝ) ≤ (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by
    have h1 : 0 ≤ (rhoG P A 0 : ℝ) := Nat.cast_nonneg _
    nlinarith [hr0]
  nlinarith [hmain, hr0sq]

set_option maxHeartbeats 1600000 in
theorem sparse_polynomial_sixth_moment (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 6 ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / P.natDegree) (by positivity)
  set Kc : ℝ := (Kgen P : ℝ)
  set δ : ℝ := ε / P.natDegree
  set K6 : ℝ := (P.natDegree : ℝ) ^ 3 * (1 + C₀ * (2 * Kc) ^ δ) +
    2 * (P.natDegree : ℝ) * C₀ * (4 * Kc) ^ δ
  have hK6 : 0 < K6 := by positivity
  refine ⟨K6, hK6, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hk2 : (2 : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hP
  have hkpos : (0 : ℝ) < (P.natDegree : ℝ) := by linarith
  set V1 : ℕ := 2 * Kgen P * M ^ P.natDegree
  set V : ℕ := 4 * Kgen P * M ^ P.natDegree
  have hV1V : V1 ≤ V := by
    have : V = 2 * V1 := by dsimp [V, V1]; ring
    omega
  set W : Finset ℤ := Finset.Icc (-(V : ℤ)) (V : ℤ)
  set S : ℝ → ℂ := fun α => ∑ x ∈ A, ePZ P x α
  classical
  have hC₀nn : 0 ≤ C₀ := by
    have h := hC₀ 1 (by norm_num)
    have h1 : ((1 : ℕ).divisors.card : ℝ) = 1 := by simp
    rw [h1] at h
    have h2 : (0 : ℝ) ≤ (1 : ℕ) ^ δ := by positivity
    dsimp [δ] at h2
    nlinarith
  -- Step 1: the sixth moment as a sum over pairs
  have hI : ((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 6 : ℝ) : ℂ) =
      ∑ w ∈ A.product A, ((rfun P A (-(P.eval w.1 - P.eval w.2)) : ℕ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have h6 : ∀ α : ℝ, ((‖S α‖ ^ 6 : ℝ) : ℂ) =
        ∑ w ∈ A.product A, eZ (P.eval w.1 - P.eval w.2) α * ((‖S α‖ ^ 4 : ℝ) : ℂ) := by
      intro α
      have hp : ((‖S α‖ ^ 6 : ℝ) : ℂ) = ((‖S α‖ ^ 4 : ℝ) : ℂ) * ((‖S α‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hp, norm_sq_sum]
      have hsum : (∑ z ∈ A.product A, ePZ P z.1 α * (starRingEnd ℂ) (ePZ P z.2 α)) =
          ∑ z ∈ A.product A, eZ (P.eval z.1 - P.eval z.2) α :=
        Finset.sum_congr rfl (fun z _ => ePZ_mul_conj P z.1 z.2 α)
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => by ring)
    rw [intervalIntegral.integral_congr (fun α _ => h6 α)]
    rw [intervalIntegral_finset_sum (A.product A)
      (fun w α => eZ (P.eval w.1 - P.eval w.2) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) (by norm_num)]
    · refine Finset.sum_congr rfl (fun w _ => ?_)
      exact integral_eZ_mul_norm_pow_four P A (P.eval w.1 - P.eval w.2)
    · intro w _
      refine Continuous.intervalIntegrable (μ := volume) ?_ 0 1
      exact (continuous_eZ _).mul
        (Complex.continuous_ofReal.comp ((continuous_sum_ePZ P A).norm.pow 4))
  have hIr : (∫ α in (0 : ℝ)..1, ‖S α‖ ^ 6) =
      ∑ w ∈ A.product A, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) := by
    have h1 : ((∫ α in (0 : ℝ)..1, ‖S α‖ ^ 6 : ℝ) : ℂ) =
        ((∑ w ∈ A.product A, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) : ℝ) : ℂ) := by
      rw [hI]; push_cast; rfl
    exact Complex.ofReal_inj.mp h1
  -- Step 2: fibre over the value of the difference
  have hmaps : ∀ w ∈ A.product A, P.eval w.1 - P.eval w.2 ∈ W := by
    intro w hw
    have hq := Finset.mem_product.mp hw
    have ha1 := Finset.mem_Icc.mp (hA hq.1)
    have ha2 := Finset.mem_Icc.mp (hA hq.2)
    have h1 := eval_sub_natAbs_le_gen P hM1 ha1.1 ha1.2 ha2.1 ha2.2
    have h2 : |(P.eval w.1 - P.eval w.2 : ℤ)| ≤ (V : ℤ) := by
      have h3 : ((P.eval w.1 - P.eval w.2).natAbs : ℤ) ≤ (V : ℤ) := by
        have h4 : (P.eval w.1 - P.eval w.2).natAbs ≤ V1 := by
          have hV1def : V1 = 2 * Kgen P * M ^ P.natDegree := rfl
          rw [hV1def]; exact h1
        have h5 : (P.eval w.1 - P.eval w.2).natAbs ≤ V := h4.trans hV1V
        omega
      rwa [Int.natCast_natAbs] at h3
    rw [Finset.mem_Icc]
    have := abs_le.mp h2
    omega
  have hfib : (∑ w ∈ A.product A, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ)) =
      ∑ T ∈ W, (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ) := by
    have h := (Finset.sum_fiberwise_of_maps_to hmaps
      (fun w : ℤ × ℤ => (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ))).symm
    rw [h]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    have h1 : ∀ w ∈ (A.product A).filter (fun w : ℤ × ℤ => P.eval w.1 - P.eval w.2 = T),
        (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) = (rfun P A (-T) : ℝ) := by
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  -- Step 3: split off `T = 0` and bound
  have hsplit : (∑ T ∈ W, (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ)) =
      (rhoG P A 0 : ℝ) * (rfun P A 0 : ℝ) +
      ∑ T ∈ W.filter (fun T : ℤ => T ≠ 0), (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ) := by
    have h0 : (0 : ℤ) ∈ W := by
      rw [Finset.mem_Icc]; omega
    have hsplit' := Finset.sum_filter_add_sum_filter_not W (fun T : ℤ => T = 0)
      (fun T => (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ))
    have hsingle : (∑ T ∈ W.filter (fun T : ℤ => T = 0),
        (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ)) = (rhoG P A 0 : ℝ) * (rfun P A 0 : ℝ) := by
      have hfil : W.filter (fun T : ℤ => T = 0) = {0} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · intro h; subst h; exact ⟨h0, rfl⟩
      rw [hfil, Finset.sum_singleton]
      simp
    rw [← hsingle, hsplit']
  have hrfun0 : (rfun P A 0 : ℝ) ≤
      ((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ * (V1 : ℝ) ^ δ) * (A.card : ℝ) ^ 2 := by
    have h := rfun_zero_bound_gen P hP hε hC₀ hM1 A hA
    have hVeq : ((2 * Kgen P * M ^ P.natDegree : ℕ) : ℝ) = (V1 : ℝ) := by
      have : V1 = 2 * Kgen P * M ^ P.natDegree := rfl
      rw [this]
    rw [hVeq] at h
    exact h
  have hne : ∀ T ∈ W.filter (fun T : ℤ => T ≠ 0),
      (rhoG P A T : ℝ) ≤ 2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ δ := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    have hT0 : T ≠ 0 := hT'.2
    have hpos : 0 < T.natAbs := Int.natAbs_pos.mpr hT0
    have h1 := hC₀ T.natAbs hpos
    have hle : (T.natAbs : ℝ) ≤ (V : ℝ) := by
      have hmem := Finset.mem_Icc.mp hT'.1
      have h2 : |(T : ℤ)| ≤ (V : ℤ) := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
      have h3 : ((T.natAbs : ℕ) : ℤ) ≤ (V : ℤ) := by rwa [Int.natCast_natAbs]
      exact_mod_cast h3
    have h3 : (T.natAbs : ℝ) ^ δ ≤ (V : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) hle (by positivity)
    have h4 : (rhoG P A T : ℝ) ≤ 2 * (P.natDegree : ℝ) * ((T.natAbs.divisors.card : ℕ) : ℝ) := by
      have h5 := rhoG_le_tau P hP A hT0
      have hcast : ((2 * (P.natDegree - 1) * (T.natAbs.divisors.card) : ℕ) : ℝ) =
          2 * ((P.natDegree - 1 : ℕ) : ℝ) * ((T.natAbs.divisors.card : ℕ) : ℝ) := by push_cast; ring
      have h6 : (rhoG P A T : ℝ) ≤
          ((2 * (P.natDegree - 1) * (T.natAbs.divisors.card) : ℕ) : ℝ) := by exact_mod_cast h5
      rw [hcast] at h6
      have hk : ((P.natDegree - 1 : ℕ) : ℝ) ≤ (P.natDegree : ℝ) := by
        have : P.natDegree - 1 ≤ P.natDegree := Nat.sub_le _ _
        exact_mod_cast this
      have h7 : 0 ≤ ((T.natAbs.divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
      have h8 : 2 * ((P.natDegree - 1 : ℕ) : ℝ) ≤ 2 * (P.natDegree : ℝ) := by linarith
      have h9 := mul_le_mul_of_nonneg_right h8 h7
      linarith
    calc (rhoG P A T : ℝ) ≤ 2 * (P.natDegree : ℝ) * ((T.natAbs.divisors.card : ℕ) : ℝ) := h4
      _ ≤ 2 * (P.natDegree : ℝ) * (C₀ * (T.natAbs : ℝ) ^ δ) := by
          have hk0' : 0 ≤ 2 * (P.natDegree : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left h1 hk0'
      _ ≤ 2 * (P.natDegree : ℝ) * (C₀ * (V : ℝ) ^ δ) := by
          have hk0' : 0 ≤ 2 * (P.natDegree : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC₀nn) hk0'
      _ = 2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ δ := by ring
  have hVdef : V = 4 * Kgen P * M ^ P.natDegree := rfl
  have hsumrfun : (∑ T ∈ W, (rfun P A T : ℝ)) = ((A.product A).card : ℝ) ^ 2 := by
    refine sum_rfun_eq P A (V : ℤ) (fun z hz => ?_)
    have hq := Finset.mem_product.mp hz
    have hq1 := Finset.mem_product.mp hq.1
    have hq2 := Finset.mem_product.mp hq.2
    have ha1 := Finset.mem_Icc.mp (hA hq1.1)
    have ha2 := Finset.mem_Icc.mp (hA hq1.2)
    have ha3 := Finset.mem_Icc.mp (hA hq2.1)
    have ha4 := Finset.mem_Icc.mp (hA hq2.2)
    have h1 := eval_sub_natAbs_le_gen P hM1 ha1.1 ha1.2 ha2.1 ha2.2
    have h2 := eval_sub_natAbs_le_gen P hM1 ha3.1 ha3.2 ha4.1 ha4.2
    have h3 := Int.natAbs_add_le (P.eval z.1.1 - P.eval z.1.2) (P.eval z.2.1 - P.eval z.2.2)
    have h4 : ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs ≤ V := by
      calc ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs
          ≤ (P.eval z.1.1 - P.eval z.1.2).natAbs + (P.eval z.2.1 - P.eval z.2.2).natAbs := h3
        _ ≤ 2 * Kgen P * M ^ P.natDegree + 2 * Kgen P * M ^ P.natDegree := Nat.add_le_add h1 h2
        _ = V := by rw [hVdef]; ring
    have h5 : |((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2))| ≤ (V : ℤ) := by
      have h7 : (((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs : ℤ) ≤
          (V : ℤ) := by omega
      rwa [Int.natCast_natAbs] at h7
    rw [Int.natCast_natAbs]
    exact h5
  have hsumrfun_neg : (∑ T ∈ W, (rfun P A (-T) : ℝ)) = (∑ T ∈ W, (rfun P A T : ℝ)) := by
    refine Finset.sum_bij (fun T _ => -T) ?_ ?_ ?_ ?_
    · intro T hT; rw [Finset.mem_Icc] at hT ⊢; omega
    · intro T₁ _ T₂ _ h; omega
    · intro T hT; refine ⟨-T, ?_, by ring⟩
      rw [Finset.mem_Icc] at hT ⊢; omega
    · intro T _; simp
  have hZ4 : ((A.product A).card : ℝ) ^ 2 = (A.card : ℝ) ^ 4 := by
    have hc : ((A.product A).card : ℝ) = (A.card : ℝ) * (A.card : ℝ) := by
      exact_mod_cast (Finset.card_product A A)
    rw [hc]; ring
  have hmain : (∑ T ∈ W.filter (fun T : ℤ => T ≠ 0),
      (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ)) ≤
      2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ δ * (A.card : ℝ) ^ 4 := by
    have h1 : (∑ T ∈ W.filter (fun T : ℤ => T ≠ 0),
        (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ)) ≤
        ∑ T ∈ W.filter (fun T : ℤ => T ≠ 0),
          2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ δ * (rfun P A (-T) : ℝ) := by
      refine Finset.sum_le_sum (fun T hT => ?_)
      have h2 := hne T hT
      have h3 : 0 ≤ (rfun P A (-T) : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    have h5 : (∑ T ∈ W.filter (fun T : ℤ => T ≠ 0), (rfun P A (-T) : ℝ)) ≤
        (A.card : ℝ) ^ 4 := by
      calc (∑ T ∈ W.filter (fun T : ℤ => T ≠ 0), (rfun P A (-T) : ℝ))
          ≤ ∑ T ∈ W, (rfun P A (-T) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun T _ _ => Nat.cast_nonneg _)
        _ = ∑ T ∈ W, (rfun P A T : ℝ) := hsumrfun_neg
        _ = ((A.product A).card : ℝ) ^ 2 := hsumrfun
        _ = (A.card : ℝ) ^ 4 := hZ4
    have h6 : 0 ≤ 2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ δ := by positivity
    nlinarith
  have hr0 : (rhoG P A 0 : ℝ) ≤ (P.natDegree : ℝ) * (A.card : ℝ) := by
    have h1 := rhoG_zero_le P (by omega) A
    have h2 : (rhoG P A 0 : ℝ) ≤ ((P.natDegree * A.card : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_mul] at h2
  -- Step 4: bound `V^δ` and `V1^δ` by constants times `M^ε`
  have hV1cast : (V1 : ℝ) = (2 * Kc) * (M : ℝ) ^ P.natDegree := by
    have : V1 = 2 * Kgen P * M ^ P.natDegree := rfl
    rw [this]
    dsimp [Kc]
    push_cast
    ring
  have hVcast : (V : ℝ) = (4 * Kc) * (M : ℝ) ^ P.natDegree := by
    have : V = 4 * Kgen P * M ^ P.natDegree := rfl
    rw [this]
    dsimp [Kc]
    push_cast
    ring
  have hδ : δ = ε / (P.natDegree : ℝ) := rfl
  have hexp : (P.natDegree : ℝ) * δ = ε := by
    rw [hδ]
    have hne : (P.natDegree : ℝ) ≠ 0 := by linarith
    field_simp
  have hV1pow : (V1 : ℝ) ^ δ ≤ (2 * Kc) ^ δ * (M : ℝ) ^ ε := by
    rw [hV1cast, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (M : ℝ) P.natDegree]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M : ℝ))]
    rw [hexp]
  have hVpow' : (V : ℝ) ^ δ ≤ (4 * Kc) ^ δ * (M : ℝ) ^ ε := by
    rw [hVcast, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (M : ℝ) P.natDegree]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M : ℝ))]
    rw [hexp]
  have hMε : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1r hε.le
  have hN34 : (A.card : ℝ) ^ 3 ≤ (A.card : ℝ) ^ 4 := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h
      calc (A.card : ℝ) ^ 3 = (A.card : ℝ) ^ 3 * 1 := by ring
        _ ≤ (A.card : ℝ) ^ 3 * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (A.card : ℝ) ^ 4 := by ring
  have hfin : (rhoG P A 0 : ℝ) * (rfun P A 0 : ℝ) +
      ∑ T ∈ W.filter (fun T : ℤ => T ≠ 0), (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ) ≤
      K6 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
    have h1 : (rhoG P A 0 : ℝ) * (rfun P A 0 : ℝ) ≤
        (P.natDegree : ℝ) * (A.card : ℝ) *
          (((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ * (V1 : ℝ) ^ δ) *
            (A.card : ℝ) ^ 2) :=
      mul_le_mul hr0 hrfun0 (Nat.cast_nonneg _) (by positivity)
    have h2 : (P.natDegree : ℝ) * (A.card : ℝ) *
          (((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ * (V1 : ℝ) ^ δ) *
            (A.card : ℝ) ^ 2) ≤
        ((P.natDegree : ℝ) ^ 3 + 2 * (P.natDegree : ℝ) ^ 2 * C₀ * (V1 : ℝ) ^ δ) *
          (A.card : ℝ) ^ 3 := by
      have heq : (P.natDegree : ℝ) * (A.card : ℝ) *
            (((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ * (V1 : ℝ) ^ δ) *
              (A.card : ℝ) ^ 2) =
          ((P.natDegree : ℝ) ^ 3 + 2 * (P.natDegree : ℝ) ^ 2 * C₀ * (V1 : ℝ) ^ δ) *
            (A.card : ℝ) ^ 3 := by ring
      exact heq.le
    have h3 : ((P.natDegree : ℝ) ^ 3 + 2 * (P.natDegree : ℝ) ^ 2 * C₀ * (V1 : ℝ) ^ δ) *
          (A.card : ℝ) ^ 3 ≤
        ((P.natDegree : ℝ) ^ 3 + 2 * (P.natDegree : ℝ) ^ 2 * C₀ * (V1 : ℝ) ^ δ) *
          (A.card : ℝ) ^ 4 := by
      have hpos : 0 ≤ (P.natDegree : ℝ) ^ 3 + 2 * (P.natDegree : ℝ) ^ 2 * C₀ * (V1 : ℝ) ^ δ := by
        positivity
      exact mul_le_mul_of_nonneg_left hN34 hpos
    have h4 : 2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ δ * (A.card : ℝ) ^ 4 ≤
        2 * (P.natDegree : ℝ) * C₀ * ((4 * Kc) ^ δ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 4 := by
      have hpos : 0 ≤ 2 * (P.natDegree : ℝ) * C₀ * (A.card : ℝ) ^ 4 := by positivity
      calc 2 * (P.natDegree : ℝ) * C₀ * (V : ℝ) ^ δ * (A.card : ℝ) ^ 4
          = (2 * (P.natDegree : ℝ) * C₀ * (A.card : ℝ) ^ 4) * (V : ℝ) ^ δ := by ring
        _ ≤ (2 * (P.natDegree : ℝ) * C₀ * (A.card : ℝ) ^ 4) * ((4 * Kc) ^ δ * (M : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left hVpow' hpos
        _ = 2 * (P.natDegree : ℝ) * C₀ * ((4 * Kc) ^ δ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 4 := by ring
    have h5 : ((P.natDegree : ℝ) ^ 3 + 2 * (P.natDegree : ℝ) ^ 2 * C₀ * (V1 : ℝ) ^ δ) *
          (A.card : ℝ) ^ 4 ≤
        ((P.natDegree : ℝ) ^ 3 + 2 * (P.natDegree : ℝ) ^ 2 * C₀ * ((2 * Kc) ^ δ * (M : ℝ) ^ ε)) *
          (A.card : ℝ) ^ 4 := by
      have hpos : 0 ≤ (A.card : ℝ) ^ 4 := by positivity
      have h6 : 2 * (P.natDegree : ℝ) ^ 2 * C₀ * (V1 : ℝ) ^ δ ≤
          2 * (P.natDegree : ℝ) ^ 2 * C₀ * ((2 * Kc) ^ δ * (M : ℝ) ^ ε) := by
        have hpos' : 0 ≤ 2 * (P.natDegree : ℝ) ^ 2 * C₀ := by positivity
        have := mul_le_mul_of_nonneg_left hV1pow hpos'
        linarith
      have := mul_le_mul_of_nonneg_right (by linarith : (P.natDegree : ℝ) ^ 3 +
          2 * (P.natDegree : ℝ) ^ 2 * C₀ * (V1 : ℝ) ^ δ ≤ (P.natDegree : ℝ) ^ 3 +
          2 * (P.natDegree : ℝ) ^ 2 * C₀ * ((2 * Kc) ^ δ * (M : ℝ) ^ ε)) hpos
      linarith
    have h7 : ((P.natDegree : ℝ) ^ 3 + 2 * (P.natDegree : ℝ) ^ 2 * C₀ *
          ((2 * Kc) ^ δ * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 4 +
        2 * (P.natDegree : ℝ) * C₀ * ((4 * Kc) ^ δ * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 4 =
        ((P.natDegree : ℝ) ^ 3 + (2 * (P.natDegree : ℝ) ^ 2 * C₀ * (2 * Kc) ^ δ +
          2 * (P.natDegree : ℝ) * C₀ * (4 * Kc) ^ δ) * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 4 := by ring
    have h8 : (P.natDegree : ℝ) ^ 3 + (2 * (P.natDegree : ℝ) ^ 2 * C₀ * (2 * Kc) ^ δ +
          2 * (P.natDegree : ℝ) * C₀ * (4 * Kc) ^ δ) * (M : ℝ) ^ ε ≤ K6 * (M : ℝ) ^ ε := by
      have h9 : (2 * (P.natDegree : ℝ) ^ 2 * C₀ * (2 * Kc) ^ δ +
          2 * (P.natDegree : ℝ) * C₀ * (4 * Kc) ^ δ) * (M : ℝ) ^ ε ≤
          ((P.natDegree : ℝ) ^ 3 * C₀ * (2 * Kc) ^ δ +
            2 * (P.natDegree : ℝ) * C₀ * (4 * Kc) ^ δ) * (M : ℝ) ^ ε := by
        have hk2' : 2 * (P.natDegree : ℝ) ^ 2 ≤ (P.natDegree : ℝ) ^ 3 := by nlinarith
        have hpos : 0 ≤ C₀ * (2 * Kc) ^ δ * (M : ℝ) ^ ε := by positivity
        have ha : 2 * (P.natDegree : ℝ) ^ 2 * C₀ * (2 * Kc) ^ δ * (M : ℝ) ^ ε ≤
            (P.natDegree : ℝ) ^ 3 * C₀ * (2 * Kc) ^ δ * (M : ℝ) ^ ε := by
          calc 2 * (P.natDegree : ℝ) ^ 2 * C₀ * (2 * Kc) ^ δ * (M : ℝ) ^ ε
              = 2 * (P.natDegree : ℝ) ^ 2 * (C₀ * (2 * Kc) ^ δ * (M : ℝ) ^ ε) := by ring
            _ ≤ (P.natDegree : ℝ) ^ 3 * (C₀ * (2 * Kc) ^ δ * (M : ℝ) ^ ε) :=
                mul_le_mul_of_nonneg_right hk2' hpos
            _ = (P.natDegree : ℝ) ^ 3 * C₀ * (2 * Kc) ^ δ * (M : ℝ) ^ ε := by ring
        linarith
      have h10 : (P.natDegree : ℝ) ^ 3 ≤ (P.natDegree : ℝ) ^ 3 * (M : ℝ) ^ ε := by
        have hk3 : 0 ≤ (P.natDegree : ℝ) ^ 3 := by positivity
        nlinarith
      have h11 : ((P.natDegree : ℝ) ^ 3 * C₀ * (2 * Kc) ^ δ +
            2 * (P.natDegree : ℝ) * C₀ * (4 * Kc) ^ δ) * (M : ℝ) ^ ε +
          (P.natDegree : ℝ) ^ 3 * (M : ℝ) ^ ε = K6 * (M : ℝ) ^ ε := by
        dsimp [K6]
        ring
      linarith
    have h12 : ((P.natDegree : ℝ) ^ 3 + (2 * (P.natDegree : ℝ) ^ 2 * C₀ * (2 * Kc) ^ δ +
          2 * (P.natDegree : ℝ) * C₀ * (4 * Kc) ^ δ) * (M : ℝ) ^ ε) * (A.card : ℝ) ^ 4 ≤
        K6 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
      have hpos : 0 ≤ (A.card : ℝ) ^ 4 := by positivity
      nlinarith
    linarith [hmain, h1, h2, h3, h4, h5, h7, h12]
  calc ∫ α in (0 : ℝ)..1, ‖S α‖ ^ 6
      = ∑ w ∈ A.product A, (rfun P A (-(P.eval w.1 - P.eval w.2)) : ℝ) := hIr
    _ = ∑ T ∈ W, (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ) := hfib
    _ = (rhoG P A 0 : ℝ) * (rfun P A 0 : ℝ) +
        ∑ T ∈ W.filter (fun T : ℤ => T ≠ 0), (rhoG P A T : ℝ) * (rfun P A (-T) : ℝ) := hsplit
    _ ≤ K6 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := hfin

/-! ### The triple fibre with prescribed linear and `P`-sums (general cubic). -/

/-- The number of ordered triples of `A` with prescribed linear sum and `P`-sum. -/
noncomputable def Tfib (P : Polynomial ℤ) (A : Finset ℤ) (s w : ℤ) : ℕ :=
  (((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
    (z.1.1 + z.1.2 + z.2) = s ∧ (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = w)).card

/-- The integer `K = S³ − V` attached to `(s,w)`, where `S = 3c₃s + 3c₂` and
`V = 27c₃²w − λS − 3μ` with `λ = 9c₃c₁ − c₂²`, `μ = 27c₃²c₀ − 9c₃c₁c₂`. -/
noncomputable def Kfib (P : Polynomial ℤ) (s w : ℤ) : ℤ :=
  (3 * P.coeff 3 * s + 3 * P.coeff 2) ^ 3 -
    (27 * (P.coeff 3) ^ 2 * w - (9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2) *
      (3 * P.coeff 3 * s + 3 * P.coeff 2) -
      3 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
        2 * (P.coeff 2) ^ 3))

lemma eval_cubic_y (P : Polynomial ℤ) (hP : P.natDegree = 3) (x : ℤ) :
    27 * (P.coeff 3) ^ 2 * P.eval x =
      (3 * P.coeff 3 * x + P.coeff 2) ^ 3 +
        (9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2) * (3 * P.coeff 3 * x + P.coeff 2) +
        (27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
          2 * (P.coeff 2) ^ 3) := by
  rw [eval_cubic P hP]
  ring

lemma triple_fibre_key (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) (s w : ℤ)
    {z : (ℤ × ℤ) × ℤ} (hz : z ∈ ((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
      (z.1.1 + z.1.2 + z.2) = s ∧ (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = w)) :
    3 * ((3 * P.coeff 3 * z.1.1 + P.coeff 2) + (3 * P.coeff 3 * z.1.2 + P.coeff 2)) *
      ((3 * P.coeff 3 * z.1.2 + P.coeff 2) + (3 * P.coeff 3 * z.2 + P.coeff 2)) *
      ((3 * P.coeff 3 * z.2 + P.coeff 2) + (3 * P.coeff 3 * z.1.1 + P.coeff 2)) =
      Kfib P s w := by
  have hz' := Finset.mem_filter.mp hz
  set y1 := 3 * P.coeff 3 * z.1.1 + P.coeff 2
  set y2 := 3 * P.coeff 3 * z.1.2 + P.coeff 2
  set y3 := 3 * P.coeff 3 * z.2 + P.coeff 2
  have hS : y1 + y2 + y3 = 3 * P.coeff 3 * s + 3 * P.coeff 2 := by
    calc y1 + y2 + y3 = 3 * P.coeff 3 * (z.1.1 + z.1.2 + z.2) + 3 * P.coeff 2 := by
          dsimp [y1, y2, y3]; ring
      _ = 3 * P.coeff 3 * s + 3 * P.coeff 2 := by rw [hz'.2.1]
  have hV : y1 ^ 3 + y2 ^ 3 + y3 ^ 3 =
      27 * (P.coeff 3) ^ 2 * w - (9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2) *
        (3 * P.coeff 3 * s + 3 * P.coeff 2) -
      3 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
        2 * (P.coeff 2) ^ 3) := by
    have h1 := eval_cubic_y P hP z.1.1
    have h2 := eval_cubic_y P hP z.1.2
    have h3 := eval_cubic_y P hP z.2
    have hsum : 27 * (P.coeff 3) ^ 2 * (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) =
        (y1 ^ 3 + y2 ^ 3 + y3 ^ 3) + (9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2) *
          (y1 + y2 + y3) +
        3 * (27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
          2 * (P.coeff 2) ^ 3) := by
      dsimp [y1, y2, y3]
      linear_combination h1 + h2 + h3
    rw [hz'.2.2, hS] at hsum
    linarith
  have hid : (y1 + y2 + y3) ^ 3 - (y1 ^ 3 + y2 ^ 3 + y3 ^ 3) =
      3 * (y1 + y2) * (y2 + y3) * (y3 + y1) := by ring
  rw [hS, hV] at hid
  dsimp [Kfib]
  linarith

lemma cubic_triple_fibre_le (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) (s w : ℤ)
    (hK : Kfib P s w ≠ 0) :
    Tfib P A s w ≤ 4 * ((Kfib P s w).natAbs.divisors).card ^ 2 := by
  classical
  set n := (Kfib P s w).natAbs
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr hK
  set F := ((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
    (z.1.1 + z.1.2 + z.2) = s ∧ (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = w)
  have hT : Tfib P A s w = F.card := rfl
  have hcard : F.card ≤ (((Finset.Icc 0 1).product (Finset.Icc 0 1)).product
      (n.divisors.product n.divisors)).card := by
    refine Finset.card_le_card_of_injOn (s := F)
      (t := ((Finset.Icc 0 1).product (Finset.Icc 0 1)).product (n.divisors.product n.divisors))
      (fun z => (((if 0 < (3 * P.coeff 3 * z.1.1 + P.coeff 2) + (3 * P.coeff 3 * z.1.2 + P.coeff 2)
          then (1 : ℕ) else 0),
        (if 0 < (3 * P.coeff 3 * z.1.2 + P.coeff 2) + (3 * P.coeff 3 * z.2 + P.coeff 2)
          then (1 : ℕ) else 0)),
        (((3 * P.coeff 3 * z.1.1 + P.coeff 2) + (3 * P.coeff 3 * z.1.2 + P.coeff 2)).natAbs,
         ((3 * P.coeff 3 * z.1.2 + P.coeff 2) + (3 * P.coeff 3 * z.2 + P.coeff 2)).natAbs))) ?_ ?_
    · intro z hz
      set A1 := (3 * P.coeff 3 * z.1.1 + P.coeff 2) + (3 * P.coeff 3 * z.1.2 + P.coeff 2)
      set A2 := (3 * P.coeff 3 * z.1.2 + P.coeff 2) + (3 * P.coeff 3 * z.2 + P.coeff 2)
      set A3 := (3 * P.coeff 3 * z.2 + P.coeff 2) + (3 * P.coeff 3 * z.1.1 + P.coeff 2)
      have hkey0 := triple_fibre_key P hP A s w hz
      have hkey : 3 * A1 * A2 * A3 = Kfib P s w := by
        dsimp [A1, A2, A3]; exact hkey0
      have hA1 : A1 ≠ 0 := by
        intro h0
        rw [h0] at hkey
        simp at hkey
        exact hK hkey.symm
      have hA2 : A2 ≠ 0 := by
        intro h0
        rw [h0] at hkey
        simp at hkey
        exact hK hkey.symm
      have hd1 : A1 ∣ Kfib P s w := by
        refine ⟨3 * A2 * A3, ?_⟩
        linarith [hkey]
      have hd2 : A2 ∣ Kfib P s w := by
        refine ⟨3 * A1 * A3, ?_⟩
        linarith [hkey]
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · show (if 0 < A1 then (1 : ℕ) else 0) ∈ Finset.Icc 0 1
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> (split_ifs <;> omega)
        · show (if 0 < A2 then (1 : ℕ) else 0) ∈ Finset.Icc 0 1
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> (split_ifs <;> omega)
      · refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd1, hn0⟩
        · exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd2, hn0⟩
    · intro z1 hz1 z2 hz2 heq
      set A1a := (3 * P.coeff 3 * z1.1.1 + P.coeff 2) + (3 * P.coeff 3 * z1.1.2 + P.coeff 2)
      set A2a := (3 * P.coeff 3 * z1.1.2 + P.coeff 2) + (3 * P.coeff 3 * z1.2 + P.coeff 2)
      set A3a := (3 * P.coeff 3 * z1.2 + P.coeff 2) + (3 * P.coeff 3 * z1.1.1 + P.coeff 2)
      set A1b := (3 * P.coeff 3 * z2.1.1 + P.coeff 2) + (3 * P.coeff 3 * z2.1.2 + P.coeff 2)
      set A2b := (3 * P.coeff 3 * z2.1.2 + P.coeff 2) + (3 * P.coeff 3 * z2.2 + P.coeff 2)
      set A3b := (3 * P.coeff 3 * z2.2 + P.coeff 2) + (3 * P.coeff 3 * z2.1.1 + P.coeff 2)
      have hkey10 := triple_fibre_key P hP A s w hz1
      have hkey20 := triple_fibre_key P hP A s w hz2
      have hkey1 : 3 * A1a * A2a * A3a = Kfib P s w := by
        dsimp [A1a, A2a, A3a]; exact hkey10
      have hkey2 : 3 * A1b * A2b * A3b = Kfib P s w := by
        dsimp [A1b, A2b, A3b]; exact hkey20
      have hsg1 : (if 0 < A1a then (1 : ℕ) else 0) = (if 0 < A1b then 1 else 0) :=
        congrArg (fun t => t.1.1) heq
      have hsg2 : (if 0 < A2a then (1 : ℕ) else 0) = (if 0 < A2b then 1 else 0) :=
        congrArg (fun t => t.1.2) heq
      have habs1 : A1a.natAbs = A1b.natAbs := congrArg (fun t => t.2.1) heq
      have habs2 : A2a.natAbs = A2b.natAbs := congrArg (fun t => t.2.2) heq
      have hne1a : A1a ≠ 0 := by
        intro h0
        rw [h0] at hkey1
        simp at hkey1
        exact hK hkey1.symm
      have hne2a : A2a ≠ 0 := by
        intro h0
        rw [h0] at hkey1
        simp at hkey1
        exact hK hkey1.symm
      have hne1b : A1b ≠ 0 := by
        intro h0
        rw [h0] at hkey2
        simp at hkey2
        exact hK hkey2.symm
      have hne2b : A2b ≠ 0 := by
        intro h0
        rw [h0] at hkey2
        simp at hkey2
        exact hK hkey2.symm
      have hA1 : A1a = A1b := by
        rcases lt_trichotomy A1a 0 with h | h | h
        · have ha0 : ¬ (0 < A1a) := by omega
          have hb' : ¬ (0 < A1b) := by
            intro hbb
            have hsg' : (0 : ℕ) = 1 := by simpa [ha0, hbb] using hsg1
            exact absurd hsg' (by decide)
          have hb2 : A1b < 0 := by omega
          have h1 : A1a = -(A1a.natAbs : ℤ) := by omega
          have h2 : A1b = -(A1b.natAbs : ℤ) := by omega
          omega
        · exact absurd h hne1a
        · have hb' : 0 < A1b := by
            by_contra hbb
            have hsg' : (1 : ℕ) = 0 := by simpa [h, hbb] using hsg1
            exact absurd hsg' (by decide)
          have h1 : A1a = (A1a.natAbs : ℤ) := by omega
          have h2 : A1b = (A1b.natAbs : ℤ) := by omega
          omega
      have hA2 : A2a = A2b := by
        rcases lt_trichotomy A2a 0 with h | h | h
        · have ha0 : ¬ (0 < A2a) := by omega
          have hb' : ¬ (0 < A2b) := by
            intro hbb
            have hsg' : (0 : ℕ) = 1 := by simpa [ha0, hbb] using hsg2
            exact absurd hsg' (by decide)
          have hb2 : A2b < 0 := by omega
          have h1 : A2a = -(A2a.natAbs : ℤ) := by omega
          have h2 : A2b = -(A2b.natAbs : ℤ) := by omega
          omega
        · exact absurd h hne2a
        · have hb' : 0 < A2b := by
            by_contra hbb
            have hsg' : (1 : ℕ) = 0 := by simpa [h, hbb] using hsg2
            exact absurd hsg' (by decide)
          have h1 : A2a = (A2a.natAbs : ℤ) := by omega
          have h2 : A2b = (A2b.natAbs : ℤ) := by omega
          omega
      have hA3 : A3a = A3b := by
        have h1 : 3 * A1a * A2a * A3a = Kfib P s w := hkey1
        have h2 : 3 * A1b * A2b * A3b = Kfib P s w := hkey2
        have h2' : 3 * A1a * A2a * A3b = Kfib P s w := by rw [← hA1, ← hA2] at h2; exact h2
        have h3 : 3 * A1a * A2a ≠ 0 := by
          have hne : 3 * A1a * A2a * A3a ≠ 0 := by rw [h1]; exact hK
          intro h0
          rw [h0, zero_mul] at hne
          exact hne rfl
        have h4 : 3 * A1a * A2a * A3a = 3 * A1a * A2a * A3b := by linarith
        exact mul_left_cancel₀ h3 h4
      -- recover the `y`'s and then the coordinates
      have hy1 : 3 * P.coeff 3 * z1.1.1 + P.coeff 2 = 3 * P.coeff 3 * z2.1.1 + P.coeff 2 := by
        have h1 : 2 * (3 * P.coeff 3 * z1.1.1 + P.coeff 2) = A1a + A3a - A2a := by
          dsimp [A1a, A2a, A3a]; ring
        have h2 : 2 * (3 * P.coeff 3 * z2.1.1 + P.coeff 2) = A1b + A3b - A2b := by
          dsimp [A1b, A2b, A3b]; ring
        linarith
      have hy2 : 3 * P.coeff 3 * z1.1.2 + P.coeff 2 = 3 * P.coeff 3 * z2.1.2 + P.coeff 2 := by
        have h1 : 2 * (3 * P.coeff 3 * z1.1.2 + P.coeff 2) = A1a + A2a - A3a := by
          dsimp [A1a, A2a, A3a]; ring
        have h2 : 2 * (3 * P.coeff 3 * z2.1.2 + P.coeff 2) = A1b + A2b - A3b := by
          dsimp [A1b, A2b, A3b]; ring
        linarith
      have hy3 : 3 * P.coeff 3 * z1.2 + P.coeff 2 = 3 * P.coeff 3 * z2.2 + P.coeff 2 := by
        have h1 : 2 * (3 * P.coeff 3 * z1.2 + P.coeff 2) = A2a + A3a - A1a := by
          dsimp [A1a, A2a, A3a]; ring
        have h2 : 2 * (3 * P.coeff 3 * z2.2 + P.coeff 2) = A2b + A3b - A1b := by
          dsimp [A1b, A2b, A3b]; ring
        linarith
      have hc3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
      have hx1 : z1.1.1 = z2.1.1 := by
        have : 3 * P.coeff 3 * (z1.1.1 - z2.1.1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hc3)
        · linarith
      have hx2 : z1.1.2 = z2.1.2 := by
        have : 3 * P.coeff 3 * (z1.1.2 - z2.1.2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hc3)
        · linarith
      have hx3 : z1.2 = z2.2 := by
        have : 3 * P.coeff 3 * (z1.2 - z2.2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hc3)
        · linarith
      exact Prod.ext (Prod.ext hx1 hx2) hx3
  rw [hT]
  have hcards : (((Finset.Icc 0 1).product (Finset.Icc 0 1)).product
      (n.divisors.product n.divisors)).card = 4 * n.divisors.card ^ 2 := by
    have h1 : (Finset.Icc 0 1).card = 2 := by rw [Nat.card_Icc]
    have h2 : ((Finset.Icc 0 1).product (Finset.Icc 0 1)).card =
        (Finset.Icc 0 1).card * (Finset.Icc 0 1).card := Finset.card_product _ _
    have h3 : (n.divisors.product n.divisors).card = n.divisors.card * n.divisors.card :=
      Finset.card_product _ _
    have h4 : (((Finset.Icc 0 1).product (Finset.Icc 0 1)).product
        (n.divisors.product n.divisors)).card =
        ((Finset.Icc 0 1).product (Finset.Icc 0 1)).card * (n.divisors.product n.divisors).card :=
      Finset.card_product _ _
    rw [h4, h2, h3, h1]
    ring
  calc F.card ≤ (((Finset.Icc 0 1).product (Finset.Icc 0 1)).product
        (n.divisors.product n.divisors)).card := hcard
    _ = 4 * n.divisors.card ^ 2 := hcards






/-! ### Degenerate triples (`K = 0`) and the two-parameter sixth moment for a general cubic. -/

lemma eval_natAbs_le_gen' (P : Polynomial ℤ) {M : ℕ} (hM : 1 ≤ M) {t : ℤ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ (M : ℤ)) :
    (P.eval t).natAbs ≤ Kgen P * M ^ P.natDegree :=
  eval_natAbs_le_gen P hM ht1 ht2

/-- The number of triples with `A₁ = 0` (i.e. `3c₃(x₁+x₂) + 2c₂ = 0`) is at most `|A|²`. -/
lemma card_triples_pair_zero_le (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) :
    ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0)).card) ≤ A.card * A.card := by
  classical
  have hcard : ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0)).card) ≤ (A.product A).card := by
    refine Finset.card_le_card_of_injOn (s := ((A.product A).product A).filter
        (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0))
      (t := A.product A) (fun z => (z.1.1, z.2)) ?_ ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hq := Finset.mem_product.mp hz'.1
      have hq1 := Finset.mem_product.mp hq.1
      exact Finset.mem_product.mpr ⟨hq1.1, hq.2⟩
    · intro z1 hz1 z2 hz2 heq
      have h1 := Finset.mem_filter.mp hz1
      have h2 := Finset.mem_filter.mp hz2
      have hx1 : z1.1.1 = z2.1.1 := by simpa using congrArg Prod.fst heq
      have hx3 : z1.2 = z2.2 := by simpa using congrArg Prod.snd heq
      have hx2 : z1.1.2 = z2.1.2 := by
        have : 3 * P.coeff 3 * (z1.1.1 + z1.1.2) = 3 * P.coeff 3 * (z2.1.1 + z2.1.2) := by
          linarith [h1.2, h2.2]
        have hc3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
        have h3 : 3 * P.coeff 3 * (z1.1.1 + z1.1.2 - (z2.1.1 + z2.1.2)) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hc3)
        · linarith
      exact Prod.ext (Prod.ext hx1 hx2) hx3
  have hp : (A.product A).card = A.card * A.card := Finset.card_product A A
  omega

/-- For `K = 0` the fibre has at most `3|A|` elements. -/
lemma Tfib_le_of_K_zero (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) (s w : ℤ)
    (hK : Kfib P s w = 0) :
    Tfib P A s w ≤ 3 * A.card := by
  classical
  set F := ((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
    (z.1.1 + z.1.2 + z.2) = s ∧ (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = w)
  have hsub : ∀ z ∈ F, 3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0 ∨
      3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0 ∨
      3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0 := by
    intro z hz
    have hkey0 := triple_fibre_key P hP A s w hz
    rw [hK] at hkey0
    set y1 := 3 * P.coeff 3 * z.1.1 + P.coeff 2
    set y2 := 3 * P.coeff 3 * z.1.2 + P.coeff 2
    set y3 := 3 * P.coeff 3 * z.2 + P.coeff 2
    have hkey : (y1 + y2) * (y2 + y3) * (y3 + y1) = 0 := by
      have : 3 * ((y1 + y2) * (y2 + y3) * (y3 + y1)) = 0 := by
        dsimp [y1, y2, y3]
        linarith [hkey0]
      linarith
    rcases mul_eq_zero.mp hkey with h | h
    · rcases mul_eq_zero.mp h with h12 | h23
      · left
        dsimp [y1, y2] at h12
        linarith
      · right; left
        dsimp [y2, y3] at h23
        linarith
    · right; right
      dsimp [y3, y1] at h
      linarith
  have h1 : (F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0)).card ≤
      A.card := by
    refine Finset.card_le_card_of_injOn (s := F.filter
        (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0))
      (t := A) (fun z => z.1.1) ?_ ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hq := Finset.mem_filter.mp hz'.1
      have hqp := Finset.mem_product.mp hq.1
      exact (Finset.mem_product.mp hqp.1).1
    · intro z1 hz1 z2 hz2 heq
      have h1' := Finset.mem_filter.mp hz1
      have h2' := Finset.mem_filter.mp hz2
      have hq1 := Finset.mem_filter.mp h1'.1
      have hq2 := Finset.mem_filter.mp h2'.1
      have hx1 : z1.1.1 = z2.1.1 := heq
      have hc3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
      have hx2 : z1.1.2 = z2.1.2 := by
        have : 3 * P.coeff 3 * (z1.1.1 + z1.1.2) = 3 * P.coeff 3 * (z2.1.1 + z2.1.2) := by
          linarith [h1'.2, h2'.2]
        have h3 : 3 * P.coeff 3 * (z1.1.1 + z1.1.2 - (z2.1.1 + z2.1.2)) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hc3)
        · linarith
      have hx3 : z1.2 = z2.2 := by
        have : z1.1.1 + z1.1.2 + z1.2 = z2.1.1 + z2.1.2 + z2.2 := by linarith [hq1.2.1, hq2.2.1]
        linarith
      exact Prod.ext (Prod.ext hx1 hx2) hx3
  have h2 : (F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0)).card ≤
      A.card := by
    refine Finset.card_le_card_of_injOn (s := F.filter
        (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0))
      (t := A) (fun z => z.1.2) ?_ ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hq := Finset.mem_filter.mp hz'.1
      have hqp := Finset.mem_product.mp hq.1
      exact (Finset.mem_product.mp hqp.1).2
    · intro z1 hz1 z2 hz2 heq
      have h1' := Finset.mem_filter.mp hz1
      have h2' := Finset.mem_filter.mp hz2
      have hq1 := Finset.mem_filter.mp h1'.1
      have hq2 := Finset.mem_filter.mp h2'.1
      have hx2 : z1.1.2 = z2.1.2 := heq
      have hc3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
      have hx3 : z1.2 = z2.2 := by
        have : 3 * P.coeff 3 * (z1.1.2 + z1.2) = 3 * P.coeff 3 * (z2.1.2 + z2.2) := by
          linarith [h1'.2, h2'.2]
        have h3 : 3 * P.coeff 3 * (z1.1.2 + z1.2 - (z2.1.2 + z2.2)) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hc3)
        · linarith
      have hx1 : z1.1.1 = z2.1.1 := by
        have : z1.1.1 + z1.1.2 + z1.2 = z2.1.1 + z2.1.2 + z2.2 := by linarith [hq1.2.1, hq2.2.1]
        linarith
      exact Prod.ext (Prod.ext hx1 hx2) hx3
  have h3 : (F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0)).card ≤
      A.card := by
    refine Finset.card_le_card_of_injOn (s := F.filter
        (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0))
      (t := A) (fun z => z.1.1) ?_ ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hq := Finset.mem_filter.mp hz'.1
      have hqp := Finset.mem_product.mp hq.1
      exact (Finset.mem_product.mp hqp.1).1
    · intro z1 hz1 z2 hz2 heq
      have h1' := Finset.mem_filter.mp hz1
      have h2' := Finset.mem_filter.mp hz2
      have hq1 := Finset.mem_filter.mp h1'.1
      have hq2 := Finset.mem_filter.mp h2'.1
      have hx1 : z1.1.1 = z2.1.1 := heq
      have hc3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
      have hx3 : z1.2 = z2.2 := by
        have : 3 * P.coeff 3 * (z1.2 + z1.1.1) = 3 * P.coeff 3 * (z2.2 + z2.1.1) := by
          linarith [h1'.2, h2'.2]
        have h3 : 3 * P.coeff 3 * (z1.2 + z1.1.1 - (z2.2 + z2.1.1)) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hc3)
        · linarith
      have hx2 : z1.1.2 = z2.1.2 := by
        have : z1.1.1 + z1.1.2 + z1.2 = z2.1.1 + z2.1.2 + z2.2 := by linarith [hq1.2.1, hq2.2.1]
        linarith
      exact Prod.ext (Prod.ext hx1 hx2) hx3
  have hcov : F ⊆ (F.filter (fun z : (ℤ × ℤ) × ℤ =>
      3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0)) ∪
      ((F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0)) ∪
      (F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0))) := by
    intro z hz
    rcases hsub z hz with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, h⟩))
  calc Tfib P A s w = F.card := rfl
    _ ≤ ((F.filter (fun z : (ℤ × ℤ) × ℤ =>
          3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0)) ∪
        ((F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0)) ∪
        (F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0)))).card :=
      Finset.card_le_card hcov
    _ ≤ (F.filter (fun z : (ℤ × ℤ) × ℤ =>
          3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0)).card +
        ((F.filter (fun z : (ℤ × ℤ) × ℤ =>
            3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0)).card +
          (F.filter (fun z : (ℤ × ℤ) × ℤ =>
            3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0)).card) := by
      have := Finset.card_union_le (F.filter (fun z : (ℤ × ℤ) × ℤ =>
          3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0))
        ((F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0)) ∪
        (F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0)))
      have := Finset.card_union_le (F.filter (fun z : (ℤ × ℤ) × ℤ =>
          3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0))
        (F.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0))
      omega
    _ ≤ A.card + (A.card + A.card) := by omega
    _ = 3 * A.card := by ring


lemma card_triples_pair23_zero_le (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) :
    ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0)).card) ≤ A.card * A.card := by
  classical
  have hcard : ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0)).card) ≤ (A.product A).card := by
    refine Finset.card_le_card_of_injOn (s := ((A.product A).product A).filter
        (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0))
      (t := A.product A) (fun z => (z.1.2, z.1.1)) ?_ ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hq := Finset.mem_product.mp hz'.1
      have hq1 := Finset.mem_product.mp hq.1
      exact Finset.mem_product.mpr ⟨hq1.2, hq1.1⟩
    · intro z1 hz1 z2 hz2 heq
      have h1 := Finset.mem_filter.mp hz1
      have h2 := Finset.mem_filter.mp hz2
      have hx2 : z1.1.2 = z2.1.2 := by simpa using congrArg Prod.fst heq
      have hx1 : z1.1.1 = z2.1.1 := by simpa using congrArg Prod.snd heq
      have hc3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
      have hx3 : z1.2 = z2.2 := by
        have : 3 * P.coeff 3 * (z1.1.2 + z1.2) = 3 * P.coeff 3 * (z2.1.2 + z2.2) := by
          linarith [h1.2, h2.2]
        have h3 : 3 * P.coeff 3 * (z1.1.2 + z1.2 - (z2.1.2 + z2.2)) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hc3)
        · linarith
      exact Prod.ext (Prod.ext hx1 hx2) hx3
  have hp : (A.product A).card = A.card * A.card := Finset.card_product A A
  omega

lemma card_triples_pair31_zero_le (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) :
    ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0)).card) ≤ A.card * A.card := by
  classical
  have hcard : ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0)).card) ≤ (A.product A).card := by
    refine Finset.card_le_card_of_injOn (s := ((A.product A).product A).filter
        (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0))
      (t := A.product A) (fun z => (z.1.1, z.1.2)) ?_ ?_
    · intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hq := Finset.mem_product.mp hz'.1
      have hq1 := Finset.mem_product.mp hq.1
      exact Finset.mem_product.mpr ⟨hq1.1, hq1.2⟩
    · intro z1 hz1 z2 hz2 heq
      have h1 := Finset.mem_filter.mp hz1
      have h2 := Finset.mem_filter.mp hz2
      have hx1 : z1.1.1 = z2.1.1 := by simpa using congrArg Prod.fst heq
      have hx2 : z1.1.2 = z2.1.2 := by simpa using congrArg Prod.snd heq
      have hc3 : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
      have hx3 : z1.2 = z2.2 := by
        have : 3 * P.coeff 3 * (z1.2 + z1.1.1) = 3 * P.coeff 3 * (z2.2 + z2.1.1) := by
          linarith [h1.2, h2.2]
        have h3 : 3 * P.coeff 3 * (z1.2 + z1.1.1 - (z2.2 + z2.1.1)) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h (mul_ne_zero (by norm_num) hc3)
        · linarith
      exact Prod.ext (Prod.ext hx1 hx2) hx3
  have hp : (A.product A).card = A.card * A.card := Finset.card_product A A
  omega

/-- The number of triples with `K = 0` is at most `3|A|²`. -/
lemma card_triples_K_zero_le (P : Polynomial ℤ) (hP : P.natDegree = 3) (A : Finset ℤ) :
    ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        Kfib P (z.1.1 + z.1.2 + z.2) (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = 0)).card) ≤
      3 * A.card * A.card := by
  classical
  set B := (A.product A).product A
  set S0 := B.filter (fun z : (ℤ × ℤ) × ℤ =>
    Kfib P (z.1.1 + z.1.2 + z.2) (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = 0)
  set S1 := B.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0)
  set S2 := B.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0)
  set S3 := B.filter (fun z : (ℤ × ℤ) × ℤ => 3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0)
  have hsub : ∀ z ∈ S0, z ∈ S1 ∨ z ∈ S2 ∨ z ∈ S3 := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hkey0 := triple_fibre_key P hP A (z.1.1 + z.1.2 + z.2)
      (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) (by
        rw [Finset.mem_filter]; exact ⟨hz'.1, rfl, rfl⟩)
    rw [hz'.2] at hkey0
    set y1 := 3 * P.coeff 3 * z.1.1 + P.coeff 2
    set y2 := 3 * P.coeff 3 * z.1.2 + P.coeff 2
    set y3 := 3 * P.coeff 3 * z.2 + P.coeff 2
    have hkey : (y1 + y2) * (y2 + y3) * (y3 + y1) = 0 := by
      have : 3 * ((y1 + y2) * (y2 + y3) * (y3 + y1)) = 0 := by
        dsimp [y1, y2, y3]
        linarith [hkey0]
      linarith
    rcases mul_eq_zero.mp hkey with h | h
    · rcases mul_eq_zero.mp h with h12 | h23
      · left
        rw [Finset.mem_filter]
        refine ⟨hz'.1, ?_⟩
        dsimp [y1, y2] at h12
        linarith
      · right; left
        rw [Finset.mem_filter]
        refine ⟨hz'.1, ?_⟩
        dsimp [y2, y3] at h23
        linarith
    · right; right
      rw [Finset.mem_filter]
      refine ⟨hz'.1, ?_⟩
      dsimp [y3, y1] at h
      linarith
  have hcov : S0 ⊆ S1 ∪ (S2 ∪ S3) := by
    intro z hz
    rcases hsub z hz with h | h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  have h1 := card_triples_pair_zero_le P hP A
  have h2 := card_triples_pair23_zero_le P hP A
  have h3 := card_triples_pair31_zero_le P hP A
  have hc1 : S1.card ≤ A.card * A.card := by
    have : S1 = ((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        3 * P.coeff 3 * (z.1.1 + z.1.2) + 2 * P.coeff 2 = 0) := rfl
    rw [this]; exact h1
  have hc2 : S2.card ≤ A.card * A.card := by
    have : S2 = ((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        3 * P.coeff 3 * (z.1.2 + z.2) + 2 * P.coeff 2 = 0) := rfl
    rw [this]; exact h2
  have hc3 : S3.card ≤ A.card * A.card := by
    have : S3 = ((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        3 * P.coeff 3 * (z.2 + z.1.1) + 2 * P.coeff 2 = 0) := rfl
    rw [this]; exact h3
  calc S0.card ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hcov
    _ ≤ S1.card + (S2 ∪ S3).card := Finset.card_union_le S1 (S2 ∪ S3)
    _ ≤ S1.card + (S2.card + S3.card) := by
        have := Finset.card_union_le S2 S3
        omega
    _ ≤ A.card * A.card + (A.card * A.card + A.card * A.card) := by omega
    _ = 3 * A.card * A.card := by ring





lemma Kfib_abs_le (P : Polynomial ℤ) (hP : P.natDegree = 3) {M : ℕ} (hM : 1 ≤ M)
    {s w : ℤ} (hs : |s| ≤ 3 * (M : ℤ)) (hw : |w| ≤ ((3 * Kgen P * M ^ 3 : ℕ) : ℤ)) :
    |Kfib P s w| ≤
      ((9 * |P.coeff 3| + 3 * |P.coeff 2|) ^ 3 +
        (81 * (P.coeff 3) ^ 2 * (Kgen P : ℤ) +
          |9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2| * (9 * |P.coeff 3| + 3 * |P.coeff 2|) +
          3 * |27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
            2 * (P.coeff 2) ^ 3|)) * (M : ℤ) ^ 3 := by
  set c3 : ℤ := P.coeff 3
  set c2 : ℤ := P.coeff 2
  set lam : ℤ := 9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2
  set mu : ℤ := 27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
    2 * (P.coeff 2) ^ 3
  set C1 : ℤ := 9 * |c3| + 3 * |c2|
  set C2 : ℤ := 81 * c3 ^ 2 * (Kgen P : ℤ) + |lam| * C1 + 3 * |mu|
  have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
  have hS : |(3 * c3 * s + 3 * c2)| ≤ C1 * (M : ℤ) := by
    have h1 : |3 * c3 * s + 3 * c2| ≤ |3 * c3 * s| + |3 * c2| := abs_add_le _ _
    have h2 : |3 * c3 * s| = 3 * |c3| * |s| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
    have h3 : |3 * c2| = 3 * |c2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
    have h4 : 3 * |c3| * |s| ≤ 3 * |c3| * (3 * (M : ℤ)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have h5 : 3 * |c2| ≤ 3 * |c2| * (M : ℤ) := by
      have hnn : 0 ≤ 3 * |c2| := by positivity
      nlinarith
    have h6 : C1 * (M : ℤ) = 9 * |c3| * (M : ℤ) + 3 * |c2| * (M : ℤ) := by dsimp [C1]; ring
    linarith
  have hV' : |(27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2) - 3 * mu)| ≤
      C2 * (M : ℤ) ^ 3 := by
    have ha1 : |(27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2)) - 3 * mu| ≤
        |27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2)| + |3 * mu| := by
      have h := abs_add_le (27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2)) (-(3 * mu))
      simpa [sub_eq_add_neg, abs_neg] using h
    have ha2 : |27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2)| ≤
        |27 * (P.coeff 3) ^ 2 * w| + |lam * (3 * c3 * s + 3 * c2)| := by
      have h := abs_add_le (27 * (P.coeff 3) ^ 2 * w) (-(lam * (3 * c3 * s + 3 * c2)))
      simpa [sub_eq_add_neg, abs_neg] using h
    have h1 : |(27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2) - 3 * mu)| ≤
        |27 * (P.coeff 3) ^ 2 * w| + |lam * (3 * c3 * s + 3 * c2)| + |3 * mu| := by
      linarith [ha1, ha2]
    have ha : |27 * (P.coeff 3) ^ 2 * w| = 27 * c3 ^ 2 * |w| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have hb : |lam * (3 * c3 * s + 3 * c2)| = |lam| * |(3 * c3 * s + 3 * c2)| := abs_mul _ _
    have hc : |3 * mu| = 3 * |mu| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
    have hVint : ((3 * Kgen P * M ^ 3 : ℕ) : ℤ) = 3 * (Kgen P : ℤ) * (M : ℤ) ^ 3 := by
      push_cast; ring
    have hw' : |w| ≤ 3 * (Kgen P : ℤ) * (M : ℤ) ^ 3 := by rw [← hVint]; exact hw
    have hd : 27 * c3 ^ 2 * |w| ≤ 81 * c3 ^ 2 * (Kgen P : ℤ) * (M : ℤ) ^ 3 := by
      have hnn : 0 ≤ 27 * c3 ^ 2 := by positivity
      calc 27 * c3 ^ 2 * |w| ≤ 27 * c3 ^ 2 * (3 * (Kgen P : ℤ) * (M : ℤ) ^ 3) :=
            mul_le_mul_of_nonneg_left hw' hnn
        _ = 81 * c3 ^ 2 * (Kgen P : ℤ) * (M : ℤ) ^ 3 := by ring
    have he : |lam| * |(3 * c3 * s + 3 * c2)| ≤ |lam| * C1 * (M : ℤ) ^ 3 := by
      have hnn : 0 ≤ |lam| := abs_nonneg lam
      have hM3 : (M : ℤ) ≤ (M : ℤ) ^ 3 := by
        calc (M : ℤ) = (M : ℤ) * 1 := by ring
          _ ≤ (M : ℤ) * (M : ℤ) ^ 2 := by
              have h2 : (1 : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_left h2 (by exact_mod_cast (Nat.zero_le M))
          _ = (M : ℤ) ^ 3 := by ring
      calc |lam| * |(3 * c3 * s + 3 * c2)| ≤ |lam| * (C1 * (M : ℤ)) :=
            mul_le_mul_of_nonneg_left hS hnn
        _ = |lam| * C1 * (M : ℤ) := by ring
        _ ≤ |lam| * C1 * (M : ℤ) ^ 3 := by
            have : 0 ≤ |lam| * C1 := by positivity
            exact mul_le_mul_of_nonneg_left hM3 this
    have hf : 3 * |mu| ≤ 3 * |mu| * (M : ℤ) ^ 3 := by
      have hnn : 0 ≤ 3 * |mu| := by positivity
      have h13 : (1 : ℤ) ≤ (M : ℤ) ^ 3 := by
        calc (1 : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
          _ ≤ (M : ℤ) ^ 3 := by
              have : (1 : ℤ) ≤ (M : ℤ) := hM1
              nlinarith
      calc 3 * |mu| = 3 * |mu| * 1 := by ring
        _ ≤ 3 * |mu| * (M : ℤ) ^ 3 := mul_le_mul_of_nonneg_left h13 hnn
    have hg : C2 * (M : ℤ) ^ 3 = 81 * c3 ^ 2 * (Kgen P : ℤ) * (M : ℤ) ^ 3 +
        |lam| * C1 * (M : ℤ) ^ 3 + 3 * |mu| * (M : ℤ) ^ 3 := by dsimp [C2]; ring
    linarith
  have hK : Kfib P s w = (3 * c3 * s + 3 * c2) ^ 3 -
      (27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2) - 3 * mu) := by
    dsimp [Kfib, lam, mu, c3, c2]
  have hKabs : |Kfib P s w| ≤ |(3 * c3 * s + 3 * c2) ^ 3| +
      |(27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2) - 3 * mu)| := by
    rw [hK]
    calc |(3 * c3 * s + 3 * c2) ^ 3 -
          (27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2) - 3 * mu)|
        ≤ |(3 * c3 * s + 3 * c2) ^ 3 - (0 : ℤ)| +
            |(0 : ℤ) - (27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2) - 3 * mu)| :=
          abs_sub_le _ 0 _
      _ = |(3 * c3 * s + 3 * c2) ^ 3| +
            |(27 * (P.coeff 3) ^ 2 * w - lam * (3 * c3 * s + 3 * c2) - 3 * mu)| := by
          rw [sub_zero, zero_sub, abs_neg]
  have hS3 : |(3 * c3 * s + 3 * c2) ^ 3| ≤ C1 ^ 3 * (M : ℤ) ^ 3 := by
    have hle : |(3 * c3 * s + 3 * c2)| ^ 3 ≤ (C1 * (M : ℤ)) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hS 3
    calc |(3 * c3 * s + 3 * c2) ^ 3| = |(3 * c3 * s + 3 * c2)| ^ 3 := abs_pow _ _
      _ ≤ (C1 * (M : ℤ)) ^ 3 := hle
      _ = C1 ^ 3 * (M : ℤ) ^ 3 := by rw [mul_pow]
  have hC3 : (C1 ^ 3 + C2) * (M : ℤ) ^ 3 = C1 ^ 3 * (M : ℤ) ^ 3 + C2 * (M : ℤ) ^ 3 := by ring
  linarith







set_option maxHeartbeats 3200000 in
theorem two_param_cubic_general (P : Polynomial ℤ) (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      (((((A.product A).product A).product (((A.product A).product A))).filter
        (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
          (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
          (P.eval z.1.1.1 + P.eval z.1.1.2 + P.eval z.1.2) =
            (P.eval z.2.1.1 + P.eval z.2.1.2 + P.eval z.2.2))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / 6) (by linarith)
  set C3 : ℤ := (9 * |P.coeff 3| + 3 * |P.coeff 2|) ^ 3 +
    (81 * (P.coeff 3) ^ 2 * (Kgen P : ℤ) +
      |9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2| * (9 * |P.coeff 3| + 3 * |P.coeff 2|) +
      3 * |27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
        2 * (P.coeff 2) ^ 3|)
  set B1 : ℝ := 4 * C₀ ^ 2 * (C3 : ℝ) ^ (ε / 3)
  refine ⟨B1 + 9, by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  classical
  set V : ℕ := 3 * Kgen P * M ^ 3
  set W : Finset (ℤ × ℤ) := (Finset.Icc 1 (3 * (M : ℤ))).product (Finset.Icc (-(V : ℤ)) (V : ℤ))
  set B := (A.product A).product A
  set F := (B.product B).filter (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
    (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
    (P.eval z.1.1.1 + P.eval z.1.1.2 + P.eval z.1.2) =
      (P.eval z.2.1.1 + P.eval z.2.1.2 + P.eval z.2.2))
  set f : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) → ℤ × ℤ := fun z =>
    (z.1.1.1 + z.1.1.2 + z.1.2, P.eval z.1.1.1 + P.eval z.1.1.2 + P.eval z.1.2)
  set g : (ℤ × ℤ) × ℤ → ℤ × ℤ := fun t =>
    (t.1.1 + t.1.2 + t.2, P.eval t.1.1 + P.eval t.1.2 + P.eval t.2)
  have hmapsB : ∀ t ∈ B, g t ∈ W := by
    intro t ht
    have hq := Finset.mem_product.mp ht
    have hq1 := Finset.mem_product.mp hq.1
    have ha1 := Finset.mem_Icc.mp (hA hq1.1)
    have ha2 := Finset.mem_Icc.mp (hA hq1.2)
    have ha3 := Finset.mem_Icc.mp (hA hq.2)
    have h1 := eval_natAbs_le_gen P hM1 ha1.1 ha1.2
    have h2 := eval_natAbs_le_gen P hM1 ha2.1 ha2.2
    have h3 := eval_natAbs_le_gen P hM1 ha3.1 ha3.2
    have hk : P.natDegree = 3 := hP
    have hVint : (V : ℤ) = 3 * (Kgen P : ℤ) * (M : ℤ) ^ 3 := by
      have : V = 3 * Kgen P * M ^ 3 := rfl
      rw [this]; push_cast; ring
    have hPsum : |(P.eval t.1.1 + P.eval t.1.2 + P.eval t.2)| ≤ (V : ℤ) := by
      have hb : |(P.eval t.1.1 + P.eval t.1.2 + P.eval t.2)| ≤
          |(P.eval t.1.1)| + |(P.eval t.1.2)| + |(P.eval t.2)| := by
        have := abs_add_le (P.eval t.1.1 + P.eval t.1.2) (P.eval t.2)
        have := abs_add_le (P.eval t.1.1) (P.eval t.1.2)
        linarith
      have hc1 : ((P.eval t.1.1).natAbs : ℤ) = |(P.eval t.1.1)| := Int.natCast_natAbs _
      have hc2 : ((P.eval t.1.2).natAbs : ℤ) = |(P.eval t.1.2)| := Int.natCast_natAbs _
      have hc3 : ((P.eval t.2).natAbs : ℤ) = |(P.eval t.2)| := Int.natCast_natAbs _
      have h1' : ((P.eval t.1.1).natAbs : ℤ) ≤ (Kgen P : ℤ) * (M : ℤ) ^ 3 := by
        rw [hk] at h1; exact_mod_cast h1
      have h2' : ((P.eval t.1.2).natAbs : ℤ) ≤ (Kgen P : ℤ) * (M : ℤ) ^ 3 := by
        rw [hk] at h2; exact_mod_cast h2
      have h3' : ((P.eval t.2).natAbs : ℤ) ≤ (Kgen P : ℤ) * (M : ℤ) ^ 3 := by
        rw [hk] at h3; exact_mod_cast h3
      linarith
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]; constructor <;> linarith
    · rw [Finset.mem_Icc]
      have := abs_le.mp hPsum
      omega
  have hmapsF : ∀ z ∈ F, f z ∈ W := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hq := Finset.mem_product.mp hz'.1
    exact hmapsB z.1 hq.1
  have hfiber : ∀ p ∈ W, (F.filter (fun z => f z = p)).card =
      Tfib P A p.1 p.2 * Tfib P A p.1 p.2 := by
    intro p _
    have heq : F.filter (fun z => f z = p) =
        (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).product
          (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)) := by
      ext z
      constructor
      · intro hz
        have hz1 := Finset.mem_filter.mp hz
        have hz2 := Finset.mem_filter.mp hz1.1
        have hq := Finset.mem_product.mp hz2.1
        have hg1 : g z.1 = p := by dsimp [f, g] at hz1 ⊢; exact hz1.2
        have hg2 : g z.2 = p := by
          have hlin : z.1.1.1 + z.1.1.2 + z.1.2 = z.2.1.1 + z.2.1.2 + z.2.2 := hz2.2.1
          have hPe : (P.eval z.1.1.1 + P.eval z.1.1.2 + P.eval z.1.2) =
              (P.eval z.2.1.1 + P.eval z.2.1.2 + P.eval z.2.2) := hz2.2.2
          have h1 : z.1.1.1 + z.1.1.2 + z.1.2 = p.1 := congrArg Prod.fst hg1
          have h2 : (P.eval z.1.1.1 + P.eval z.1.1.2 + P.eval z.1.2) = p.2 :=
            congrArg Prod.snd hg1
          exact Prod.ext (by linarith) (by linarith)
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq.1, hg1⟩,
          Finset.mem_filter.mpr ⟨hq.2, hg2⟩⟩
      · intro hz
        have hq := Finset.mem_product.mp hz
        have h1 := Finset.mem_filter.mp hq.1
        have h2 := Finset.mem_filter.mp hq.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.1, h2.1⟩, ?_⟩, ?_⟩
        · have ha : g z.1 = p := h1.2
          have hb : g z.2 = p := h2.2
          exact ⟨by linarith [congrArg Prod.fst ha, congrArg Prod.fst hb],
            by linarith [congrArg Prod.snd ha, congrArg Prod.snd hb]⟩
        · dsimp [f]
          have ha : g z.1 = p := h1.2
          dsimp [g] at ha
          exact ha
    have hT : (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).card = Tfib P A p.1 p.2 := by
      have hset : B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p) =
          B.filter (fun t : (ℤ × ℤ) × ℤ => (t.1.1 + t.1.2 + t.2) = p.1 ∧
            (P.eval t.1.1 + P.eval t.1.2 + P.eval t.2) = p.2) := by
        ext t
        simp only [Finset.mem_filter, g]
        constructor
        · rintro ⟨ht, hg⟩
          exact ⟨ht, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
        · rintro ⟨ht, h1, h2⟩
          exact ⟨ht, Prod.ext h1 h2⟩
      rw [hset]
      rfl
    calc (F.filter (fun z => f z = p)).card
        = ((B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).product
            (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p))).card := by rw [heq]
      _ = (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).card *
            (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).card := Finset.card_product _ _
      _ = Tfib P A p.1 p.2 * Tfib P A p.1 p.2 := by rw [hT]
  have hF : F.card = ∑ p ∈ W, Tfib P A p.1 p.2 * Tfib P A p.1 p.2 := by
    have hsum := (Finset.sum_fiberwise_of_maps_to hmapsF (fun _ => (1 : ℕ))).symm
    have hsum' : F.card = ∑ p ∈ W, (F.filter (fun z => f z = p)).card := by simpa using hsum
    rw [hsum']
    exact Finset.sum_congr rfl (fun p hp => hfiber p hp)
  have hsumT : (∑ p ∈ W, Tfib P A p.1 p.2) = B.card := by
    have hsum := (Finset.sum_fiberwise_of_maps_to hmapsB (fun _ => (1 : ℕ))).symm
    have hsum' : B.card = ∑ p ∈ W, (B.filter (fun t => g t = p)).card := by simpa using hsum
    rw [hsum']
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hT : (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).card = Tfib P A p.1 p.2 := by
      have hset : B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p) =
          B.filter (fun t : (ℤ × ℤ) × ℤ => (t.1.1 + t.1.2 + t.2) = p.1 ∧
            (P.eval t.1.1 + P.eval t.1.2 + P.eval t.2) = p.2) := by
        ext t
        simp only [Finset.mem_filter, g]
        constructor
        · rintro ⟨ht, hg⟩
          exact ⟨ht, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
        · rintro ⟨ht, h1, h2⟩
          exact ⟨ht, Prod.ext h1 h2⟩
      rw [hset]
      rfl
    exact hT
  have hBcard : B.card = A.card ^ 3 := by
    have h1 : (A.product A).card = A.card * A.card := Finset.card_product A A
    have h2 : B.card = (A.product A).card * A.card := Finset.card_product _ _
    rw [h2, h1]
    ring
  have hKbound : ∀ p ∈ W, |Kfib P p.1 p.2| ≤ C3 * (M : ℤ) ^ 3 := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have hs1 := Finset.mem_Icc.mp hp'.1
    have hs2 := Finset.mem_Icc.mp hp'.2
    have hs : |p.1| ≤ 3 * (M : ℤ) := abs_le.mpr ⟨by linarith [hs1.1], hs1.2⟩
    have hw : |p.2| ≤ ((3 * Kgen P * M ^ 3 : ℕ) : ℤ) := abs_le.mpr ⟨hs2.1, hs2.2⟩
    have h := Kfib_abs_le P hP hM1 hs hw
    dsimp [C3]
    linarith
  set W1 := W.filter (fun p => Kfib P p.1 p.2 ≠ 0)
  set W0 := W.filter (fun p => Kfib P p.1 p.2 = 0)
  have hsplit : (∑ p ∈ W, Tfib P A p.1 p.2 * Tfib P A p.1 p.2) =
      (∑ p ∈ W1, Tfib P A p.1 p.2 * Tfib P A p.1 p.2) +
      (∑ p ∈ W0, Tfib P A p.1 p.2 * Tfib P A p.1 p.2) := by
    have h := Finset.sum_filter_add_sum_filter_not W (fun p => Kfib P p.1 p.2 = 0)
      (fun p => Tfib P A p.1 p.2 * Tfib P A p.1 p.2)
    have h1 : W.filter (fun p => ¬ Kfib P p.1 p.2 = 0) = W1 :=
      Finset.filter_congr (fun p _ => by simp)
    have h0 : W.filter (fun p => Kfib P p.1 p.2 = 0) = W0 := rfl
    rw [h1, h0] at h
    omega
  have hnd : ((∑ p ∈ W1, Tfib P A p.1 p.2 * Tfib P A p.1 p.2) : ℝ) ≤
      B1 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have h1 : (∑ p ∈ W1, (Tfib P A p.1 p.2 : ℝ) * (Tfib P A p.1 p.2 : ℝ)) ≤
        ∑ p ∈ W1, B1 * (M : ℝ) ^ ε * (Tfib P A p.1 p.2 : ℝ) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hp' := Finset.mem_filter.mp hp
      have hK0 : Kfib P p.1 p.2 ≠ 0 := hp'.2
      have hfib := cubic_triple_fibre_le P hP A p.1 p.2 hK0
      have htau := hC₀ (Kfib P p.1 p.2).natAbs (Int.natAbs_pos.mpr hK0)
      have hKb := hKbound p hp'.1
      have hKbn : ((Kfib P p.1 p.2).natAbs : ℝ) ≤ (C3 : ℝ) * (M : ℝ) ^ 3 := by
        have h2 : ((Kfib P p.1 p.2).natAbs : ℤ) ≤ C3 * (M : ℤ) ^ 3 := by
          rw [Int.natCast_natAbs]; exact hKb
        have h3 : ((Kfib P p.1 p.2).natAbs : ℝ) ≤ ((C3 * (M : ℤ) ^ 3 : ℤ) : ℝ) :=
          Int.cast_le.mpr h2
        have h4 : ((C3 * (M : ℤ) ^ 3 : ℤ) : ℝ) = (C3 : ℝ) * (M : ℝ) ^ 3 := by push_cast; ring
        linarith
      have htau2 : (((Kfib P p.1 p.2).natAbs.divisors.card : ℕ) : ℝ) ^ 2 ≤
          C₀ ^ 2 * ((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 3) := by
        have h4 : (((Kfib P p.1 p.2).natAbs.divisors.card : ℕ) : ℝ) ≤
            C₀ * ((Kfib P p.1 p.2).natAbs : ℝ) ^ (ε / 6) := htau
        have h5 : ((Kfib P p.1 p.2).natAbs : ℝ) ^ (ε / 6) ≤ ((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 6) :=
          Real.rpow_le_rpow (by positivity) hKbn (by positivity)
        have hC₀nn : 0 ≤ C₀ := hC₀pos.le
        have h6 : (((Kfib P p.1 p.2).natAbs.divisors.card : ℕ) : ℝ) ≤
            C₀ * ((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 6) := by nlinarith
        have h7 : (C₀ * ((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 6)) ^ 2 =
            C₀ ^ 2 * (((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 6)) ^ 2 := by ring
        have h8 : (((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 6)) ^ 2 =
            ((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 3) := by
          rw [← Real.rpow_natCast (((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 6)) 2]
          rw [← Real.rpow_mul (by positivity)]
          congr 1
          ring
        have h9 : 0 ≤ (((Kfib P p.1 p.2).natAbs.divisors.card : ℕ) : ℝ) := by positivity
        nlinarith
      have hfibR : (Tfib P A p.1 p.2 : ℝ) ≤
          4 * (((Kfib P p.1 p.2).natAbs.divisors.card : ℕ) : ℝ) ^ 2 := by exact_mod_cast hfib
      have hC3pos : 0 ≤ (C3 : ℝ) := by
        have : 0 ≤ C3 := by dsimp [C3]; positivity
        exact_mod_cast this
      have h10 : ((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 3) = (C3 : ℝ) ^ (ε / 3) * (M : ℝ) ^ ε := by
        rw [Real.mul_rpow hC3pos (by positivity), ← Real.rpow_natCast (M : ℝ) 3]
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M : ℝ))]
        congr 1
        push_cast
        ring
      have hTnn : 0 ≤ (Tfib P A p.1 p.2 : ℝ) := Nat.cast_nonneg _
      have hB1 : B1 * (M : ℝ) ^ ε = 4 * C₀ ^ 2 * ((C3 : ℝ) * (M : ℝ) ^ 3) ^ (ε / 3) := by
        dsimp [B1]
        rw [h10]
        ring
      nlinarith
    have hcast : ((∑ p ∈ W1, Tfib P A p.1 p.2 * Tfib P A p.1 p.2) : ℝ) =
        ∑ p ∈ W1, (Tfib P A p.1 p.2 : ℝ) * (Tfib P A p.1 p.2 : ℝ) := by push_cast; rfl
    rw [hcast]
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    have h2 : (∑ p ∈ W1, (Tfib P A p.1 p.2 : ℝ)) ≤ (A.card : ℝ) ^ 3 := by
      calc (∑ p ∈ W1, (Tfib P A p.1 p.2 : ℝ))
          ≤ ∑ p ∈ W, (Tfib P A p.1 p.2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun p _ _ => Nat.cast_nonneg _)
        _ = (B.card : ℝ) := by exact_mod_cast hsumT
        _ = (A.card : ℝ) ^ 3 := by rw [hBcard]; push_cast; ring
    have hB1nn : 0 ≤ B1 * (M : ℝ) ^ ε := by
      have : 0 ≤ B1 := by dsimp [B1]; positivity
      positivity
    nlinarith
  have hdeg : ((∑ p ∈ W0, Tfib P A p.1 p.2 * Tfib P A p.1 p.2) : ℝ) ≤ 9 * (A.card : ℝ) ^ 3 := by
    have h1 : (∑ p ∈ W0, (Tfib P A p.1 p.2 : ℝ) * (Tfib P A p.1 p.2 : ℝ)) ≤
        ∑ p ∈ W0, 3 * (A.card : ℝ) * (Tfib P A p.1 p.2 : ℝ) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hp' := Finset.mem_filter.mp hp
      have hT := Tfib_le_of_K_zero P hP A p.1 p.2 hp'.2
      have hTr : (Tfib P A p.1 p.2 : ℝ) ≤ 3 * (A.card : ℝ) := by exact_mod_cast hT
      have hnn : 0 ≤ (Tfib P A p.1 p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hcast : ((∑ p ∈ W0, Tfib P A p.1 p.2 * Tfib P A p.1 p.2) : ℝ) =
        ∑ p ∈ W0, (Tfib P A p.1 p.2 : ℝ) * (Tfib P A p.1 p.2 : ℝ) := by push_cast; rfl
    rw [hcast]
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    have h2 : (∑ p ∈ W0, (Tfib P A p.1 p.2 : ℝ)) ≤ 3 * (A.card : ℝ) * (A.card : ℝ) := by
      have hmapsB0 : ∀ t ∈ B.filter (fun t => Kfib P (g t).1 (g t).2 = 0),
          g t ∈ W0 := by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        have h := hmapsB t ht'.1
        refine Finset.mem_filter.mpr ⟨h, ?_⟩
        dsimp [g] at ht' ⊢
        exact ht'.2
      have hsum := (Finset.sum_fiberwise_of_maps_to hmapsB0 (fun _ => (1 : ℕ))).symm
      have hsum' : (B.filter (fun t => Kfib P (g t).1 (g t).2 = 0)).card =
          ∑ p ∈ W0, ((B.filter (fun t => Kfib P (g t).1 (g t).2 = 0)).filter
            (fun t => g t = p)).card := by simpa using hsum
      have hfib : ∀ p ∈ W0,
          ((B.filter (fun t => Kfib P (g t).1 (g t).2 = 0)).filter (fun t => g t = p)).card =
            Tfib P A p.1 p.2 := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have heq : (B.filter (fun t => Kfib P (g t).1 (g t).2 = 0)).filter (fun t => g t = p) =
            B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p) := by
          ext t
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨ht, _⟩, hg⟩; exact ⟨ht, hg⟩
          · rintro ⟨ht, hg⟩
            refine ⟨⟨ht, ?_⟩, hg⟩
            have h1 : t.1.1 + t.1.2 + t.2 = p.1 := congrArg Prod.fst hg
            have h2 : (P.eval t.1.1 + P.eval t.1.2 + P.eval t.2) = p.2 := congrArg Prod.snd hg
            dsimp [g]
            rw [h1, h2]
            exact hp'.2
        rw [heq]
        have hT : (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).card = Tfib P A p.1 p.2 := by
          have hset : B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p) =
              B.filter (fun t : (ℤ × ℤ) × ℤ => (t.1.1 + t.1.2 + t.2) = p.1 ∧
                (P.eval t.1.1 + P.eval t.1.2 + P.eval t.2) = p.2) := by
            ext t
            simp only [Finset.mem_filter, g]
            constructor
            · rintro ⟨ht, hg⟩
              exact ⟨ht, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
            · rintro ⟨ht, h1, h2⟩
              exact ⟨ht, Prod.ext h1 h2⟩
          rw [hset]
          rfl
        exact hT
      have hsum'' : (B.filter (fun t => Kfib P (g t).1 (g t).2 = 0)).card =
          ∑ p ∈ W0, Tfib P A p.1 p.2 := by
        rw [hsum']
        exact Finset.sum_congr rfl (fun p hp => hfib p hp)
      have hcard := card_triples_K_zero_le P hP A
      have heqB : B.filter (fun t => Kfib P (g t).1 (g t).2 = 0) =
          ((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
            Kfib P (z.1.1 + z.1.2 + z.2) (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = 0) := rfl
      rw [heqB] at hsum''
      have hle : (∑ p ∈ W0, Tfib P A p.1 p.2) ≤ 3 * A.card * A.card := by
        rw [← hsum'']; exact hcard
      exact_mod_cast hle
    have h3 : 3 * (A.card : ℝ) * (3 * (A.card : ℝ) * (A.card : ℝ)) = 9 * (A.card : ℝ) ^ 3 := by ring
    nlinarith
  have hMε : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1r hε.le
  have hfinal : (F.card : ℝ) ≤ (B1 + 9) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have h1 : (F.card : ℝ) =
        ((∑ p ∈ W1, Tfib P A p.1 p.2 * Tfib P A p.1 p.2) : ℝ) +
        ((∑ p ∈ W0, Tfib P A p.1 p.2 * Tfib P A p.1 p.2) : ℝ) := by
      rw [hF, hsplit]
      push_cast
      ring
    have hNnn : 0 ≤ (A.card : ℝ) ^ 3 := by positivity
    have h6 : 9 * (A.card : ℝ) ^ 3 ≤ 9 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by nlinarith
    nlinarith [hnd, hdeg]
  exact hfinal


/-- Quadratic triple fibre: the triples with prescribed `Σx = s` and `Σx² = q` inject into the
integer points of the conic `3X² + Y² = 6q − 2s²` (with `X = 2x + y − s`, `Y = 3y − s`). -/
lemma quadratic_triple_fibre_conic (A : Finset ℤ) (s q : ℤ) :
    ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        (z.1.1 + z.1.2 + z.2) = s ∧ (z.1.1 ^ 2 + z.1.2 ^ 2 + z.2 ^ 2) = q)).card) ≤
      ((((Finset.Icc (-((6 * q - 2 * s ^ 2).natAbs : ℤ)) ((6 * q - 2 * s ^ 2).natAbs : ℤ)).product
          (Finset.Icc (-((6 * q - 2 * s ^ 2).natAbs : ℤ)) ((6 * q - 2 * s ^ 2).natAbs : ℤ))).filter
        (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + p.2 ^ 2 = 6 * q - 2 * s ^ 2)).card) := by
  classical
  set n : ℤ := 6 * q - 2 * s ^ 2
  set R : Finset (ℤ × ℤ) := (Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ)).product
    (Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ))
  refine Finset.card_le_card_of_injOn (s := ((A.product A).product A).filter
      (fun z : (ℤ × ℤ) × ℤ => (z.1.1 + z.1.2 + z.2) = s ∧ (z.1.1 ^ 2 + z.1.2 ^ 2 + z.2 ^ 2) = q))
    (t := R.filter (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + p.2 ^ 2 = n))
    (fun z => (2 * z.1.1 + z.1.2 - s, 3 * z.1.2 - s)) ?_ ?_
  · intro z hz
    have hz' := Finset.mem_filter.mp hz
    have h1 : z.1.1 + z.1.2 + z.2 = s := hz'.2.1
    have h2 : z.1.1 ^ 2 + z.1.2 ^ 2 + z.2 ^ 2 = q := hz'.2.2
    have hz3 : z.2 = s - z.1.1 - z.1.2 := by linarith
    have hid : 3 * (2 * z.1.1 + z.1.2 - s) ^ 2 + (3 * z.1.2 - s) ^ 2 = n := by
      dsimp [n]
      rw [hz3] at h2
      linarith
    have hY2 : (3 * z.1.2 - s) ^ 2 ≤ n := by linarith [sq_nonneg (2 * z.1.1 + z.1.2 - s)]
    have hX2 : (2 * z.1.1 + z.1.2 - s) ^ 2 ≤ n := by linarith [sq_nonneg (3 * z.1.2 - s)]
    have hn0 : 0 ≤ n := by linarith [sq_nonneg (3 * z.1.2 - s)]
    have hn1 : 1 ≤ n ∨ n = 0 := by
      rcases lt_or_eq_of_le hn0 with h | h
      · left; omega
      · right; exact h.symm
    have hY : |3 * z.1.2 - s| ≤ n.natAbs := by
      rcases hn1 with hn | hn
      · have hnn : n.natAbs = n := by omega
        rw [hnn]
        have : |3 * z.1.2 - s| ^ 2 ≤ n := by rw [sq_abs]; exact hY2
        nlinarith [abs_nonneg (3 * z.1.2 - s)]
      · have : (3 * z.1.2 - s) ^ 2 = 0 := by linarith [sq_nonneg (3 * z.1.2 - s)]
        have hzero : 3 * z.1.2 - s = 0 := by nlinarith
        have hnn : n.natAbs = 0 := by omega
        rw [hzero, hnn]
        simp
    have hX : |2 * z.1.1 + z.1.2 - s| ≤ n.natAbs := by
      rcases hn1 with hn | hn
      · have hnn : n.natAbs = n := by omega
        rw [hnn]
        have : |2 * z.1.1 + z.1.2 - s| ^ 2 ≤ n := by rw [sq_abs]; exact hX2
        nlinarith [abs_nonneg (2 * z.1.1 + z.1.2 - s)]
      · have : (2 * z.1.1 + z.1.2 - s) ^ 2 = 0 := by linarith [sq_nonneg (2 * z.1.1 + z.1.2 - s)]
        have hzero : 2 * z.1.1 + z.1.2 - s = 0 := by nlinarith
        have hnn : n.natAbs = 0 := by omega
        rw [hzero, hnn]
        simp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hid⟩
    · rw [Finset.mem_Icc]
      have := abs_le.mp hX
      omega
    · rw [Finset.mem_Icc]
      have := abs_le.mp hY
      omega
  · intro z1 hz1 z2 hz2 heq
    have hz1' := Finset.mem_filter.mp hz1
    have hz2' := Finset.mem_filter.mp hz2
    have hY : 3 * z1.1.2 - s = 3 * z2.1.2 - s := by simpa using congrArg Prod.snd heq
    have hX : 2 * z1.1.1 + z1.1.2 - s = 2 * z2.1.1 + z2.1.2 - s := by
      simpa using congrArg Prod.fst heq
    have hy : z1.1.2 = z2.1.2 := by linarith
    have hx : z1.1.1 = z2.1.1 := by linarith
    have h3 : z1.2 = z2.2 := by linarith [hz1'.2.1, hz2'.2.1]
    exact Prod.ext (Prod.ext hx hy) h3







set_option maxHeartbeats 3200000 in
theorem sparse_quadratic_two_param_sixth
    (hrep : ∀ n : ℤ, (((Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ)).product
        (Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ))).filter
        (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + p.2 ^ 2 = n)).card ≤ 2 * n.natAbs.divisors.card + 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      (((((A.product A).product A).product (((A.product A).product A))).filter
        (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
          (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
          (z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2 ^ 2) = (z.2.1.1 ^ 2 + z.2.1.2 ^ 2 + z.2.2 ^ 2))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / 2) (by linarith)
  refine ⟨2 * C₀ * 36 ^ (ε / 2) + 1, ?_, ?_⟩
  · have h1 : 0 < C₀ := hC₀pos
    have h2 : 0 < (36 : ℝ) ^ (ε / 2) := by positivity
    have h3 : 0 < 2 * C₀ * (36 : ℝ) ^ (ε / 2) := mul_pos (mul_pos (by norm_num) h1) h2
    linarith
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  classical
  set B := (A.product A).product A
  set F := (B.product B).filter (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
    (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
    (z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2 ^ 2) = (z.2.1.1 ^ 2 + z.2.1.2 ^ 2 + z.2.2 ^ 2))
  set f : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) → ℤ × ℤ := fun z =>
    (z.1.1.1 + z.1.1.2 + z.1.2, z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2 ^ 2)
  set g : (ℤ × ℤ) × ℤ → ℤ × ℤ := fun t =>
    (t.1.1 + t.1.2 + t.2, t.1.1 ^ 2 + t.1.2 ^ 2 + t.2 ^ 2)
  set W : Finset (ℤ × ℤ) := (Finset.Icc 1 (3 * (M : ℤ))).product (Finset.Icc 1 (3 * (M : ℤ) ^ 2))
  set T2 : ℤ → ℤ → ℕ := fun s q =>
    (B.filter (fun t : (ℤ × ℤ) × ℤ => (t.1.1 + t.1.2 + t.2) = s ∧ (t.1.1 ^ 2 + t.1.2 ^ 2 + t.2 ^ 2) = q)).card
  have hmapsB : ∀ t ∈ B, g t ∈ W := by
    intro t ht
    have hq := Finset.mem_product.mp ht
    have hq1 := Finset.mem_product.mp hq.1
    have ha1 := Finset.mem_Icc.mp (hA hq1.1)
    have ha2 := Finset.mem_Icc.mp (hA hq1.2)
    have ha3 := Finset.mem_Icc.mp (hA hq.2)
    have hM1z : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_Icc]; constructor <;> linarith
    · rw [Finset.mem_Icc]
      have h1 : (1 : ℤ) ≤ t.1.1 ^ 2 + t.1.2 ^ 2 + t.2 ^ 2 := by nlinarith
      have h2 : t.1.1 ^ 2 + t.1.2 ^ 2 + t.2 ^ 2 ≤ 3 * (M : ℤ) ^ 2 := by nlinarith
      exact ⟨h1, h2⟩
  have hmapsF : ∀ z ∈ F, f z ∈ W := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have hq := Finset.mem_product.mp hz'.1
    exact hmapsB z.1 hq.1
  have hT2 : ∀ p ∈ W, (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).card = T2 p.1 p.2 := by
    intro p _
    have hset : B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p) =
        B.filter (fun t : (ℤ × ℤ) × ℤ => (t.1.1 + t.1.2 + t.2) = p.1 ∧
          (t.1.1 ^ 2 + t.1.2 ^ 2 + t.2 ^ 2) = p.2) := by
      ext t
      simp only [Finset.mem_filter, g]
      constructor
      · rintro ⟨ht, hg⟩
        exact ⟨ht, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
      · rintro ⟨ht, h1, h2⟩
        exact ⟨ht, Prod.ext h1 h2⟩
    rw [hset]
    try rfl
  have hfiber : ∀ p ∈ W, (F.filter (fun z => f z = p)).card = T2 p.1 p.2 * T2 p.1 p.2 := by
    intro p hp
    have heq : F.filter (fun z => f z = p) =
        (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).product
          (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)) := by
      ext z
      constructor
      · intro hz
        have hz1 := Finset.mem_filter.mp hz
        have hz2 := Finset.mem_filter.mp hz1.1
        have hq := Finset.mem_product.mp hz2.1
        have hg1 : g z.1 = p := by dsimp [f, g] at hz1 ⊢; exact hz1.2
        have hg2 : g z.2 = p := by
          have hlin : z.1.1.1 + z.1.1.2 + z.1.2 = z.2.1.1 + z.2.1.2 + z.2.2 := hz2.2.1
          have hsq : z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2 ^ 2 = z.2.1.1 ^ 2 + z.2.1.2 ^ 2 + z.2.2 ^ 2 :=
            hz2.2.2
          have h1 : z.1.1.1 + z.1.1.2 + z.1.2 = p.1 := congrArg Prod.fst hg1
          have h2 : z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2 ^ 2 = p.2 := congrArg Prod.snd hg1
          exact Prod.ext (by linarith) (by linarith)
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq.1, hg1⟩,
          Finset.mem_filter.mpr ⟨hq.2, hg2⟩⟩
      · intro hz
        have hq := Finset.mem_product.mp hz
        have h1 := Finset.mem_filter.mp hq.1
        have h2 := Finset.mem_filter.mp hq.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.1, h2.1⟩, ?_⟩, ?_⟩
        · have ha : g z.1 = p := h1.2
          have hb : g z.2 = p := h2.2
          exact ⟨by linarith [congrArg Prod.fst ha, congrArg Prod.fst hb],
            by linarith [congrArg Prod.snd ha, congrArg Prod.snd hb]⟩
        · dsimp [f]
          have ha : g z.1 = p := h1.2
          dsimp [g] at ha
          exact ha
    have hT := hT2 p hp
    calc (F.filter (fun z => f z = p)).card
        = ((B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).product
            (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p))).card := by rw [heq]
      _ = (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).card *
            (B.filter (fun t : (ℤ × ℤ) × ℤ => g t = p)).card := Finset.card_product _ _
      _ = T2 p.1 p.2 * T2 p.1 p.2 := by rw [hT]
  have hF : F.card = ∑ p ∈ W, T2 p.1 p.2 * T2 p.1 p.2 := by
    have hsum := (Finset.sum_fiberwise_of_maps_to hmapsF (fun _ => (1 : ℕ))).symm
    have hsum' : F.card = ∑ p ∈ W, (F.filter (fun z => f z = p)).card := by simpa using hsum
    rw [hsum']
    exact Finset.sum_congr rfl (fun p hp => hfiber p hp)
  have hsumT : (∑ p ∈ W, T2 p.1 p.2) = B.card := by
    have hsum := (Finset.sum_fiberwise_of_maps_to hmapsB (fun _ => (1 : ℕ))).symm
    have hsum' : B.card = ∑ p ∈ W, (B.filter (fun t => g t = p)).card := by simpa using hsum
    rw [hsum']
    exact Finset.sum_congr rfl (fun p hp => hT2 p hp)
  have hBcard : B.card = A.card ^ 3 := by
    have h1 : (A.product A).card = A.card * A.card := Finset.card_product A A
    have h2 : B.card = (A.product A).card * A.card := Finset.card_product _ _
    rw [h2, h1]
    try ring
  have hbound : ∀ p ∈ W, (T2 p.1 p.2 : ℝ) ≤ (2 * C₀ * 36 ^ (ε / 2) + 1) * (M : ℝ) ^ ε := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have hs := Finset.mem_Icc.mp hp'.1
    have hq := Finset.mem_Icc.mp hp'.2
    have hM1z : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
    have hn : |(6 * p.2 - 2 * p.1 ^ 2)| ≤ 36 * (M : ℤ) ^ 2 := by
      have h1 : |(6 * p.2 - 2 * p.1 ^ 2)| ≤ |6 * p.2| + |2 * p.1 ^ 2| := by
        have := abs_sub_le (6 * p.2) (0 : ℤ) (2 * p.1 ^ 2)
        simpa using this
      have h2 : |6 * p.2| ≤ 6 * (3 * (M : ℤ) ^ 2) := by
        have : |p.2| ≤ 3 * (M : ℤ) ^ 2 := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
        have hnn : (0 : ℤ) ≤ 6 := by norm_num
        have : |6 * p.2| = 6 * |p.2| := by rw [abs_mul, abs_of_nonneg hnn]
        rw [this]
        exact mul_le_mul_of_nonneg_left ‹|p.2| ≤ 3 * (M : ℤ) ^ 2› hnn
      have h3 : |2 * p.1 ^ 2| ≤ 2 * (3 * (M : ℤ)) ^ 2 := by
        have : |p.1| ≤ 3 * (M : ℤ) := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
        have hnn : (0 : ℤ) ≤ 2 := by norm_num
        have habs : |2 * p.1 ^ 2| = 2 * |p.1| ^ 2 := by
          rw [abs_mul, abs_of_nonneg hnn, abs_pow]
        rw [habs]
        have : |p.1| ^ 2 ≤ (3 * (M : ℤ)) ^ 2 := by
          have := abs_nonneg p.1
          nlinarith
        exact mul_le_mul_of_nonneg_left this hnn
      linarith
    have hconic := quadratic_triple_fibre_conic A p.1 p.2
    have hrep' := hrep (6 * p.2 - 2 * p.1 ^ 2)
    have hnat : ((6 * p.2 - 2 * p.1 ^ 2).natAbs : ℝ) ≤ 36 * (M : ℝ) ^ 2 := by
      have : ((6 * p.2 - 2 * p.1 ^ 2).natAbs : ℤ) = |(6 * p.2 - 2 * p.1 ^ 2)| := Int.natCast_natAbs _
      have h2 : ((6 * p.2 - 2 * p.1 ^ 2).natAbs : ℤ) ≤ 36 * (M : ℤ) ^ 2 := by rw [this]; exact hn
      have h3 : ((6 * p.2 - 2 * p.1 ^ 2).natAbs : ℝ) ≤ ((36 * (M : ℤ) ^ 2 : ℤ) : ℝ) :=
        Int.cast_le.mpr h2
      have h4 : ((36 * (M : ℤ) ^ 2 : ℤ) : ℝ) = 36 * (M : ℝ) ^ 2 := by push_cast; ring
      linarith
    have htau : (((6 * p.2 - 2 * p.1 ^ 2).natAbs.divisors.card : ℕ) : ℝ) ≤
        C₀ * (36 * (M : ℝ) ^ 2) ^ (ε / 2) := by
      by_cases h0 : (6 * p.2 - 2 * p.1 ^ 2).natAbs = 0
      · simp [h0]
        have : (0 : ℝ) ≤ C₀ * (36 * (M : ℝ) ^ 2) ^ (ε / 2) := by positivity
        linarith
      · have hpos : 0 < (6 * p.2 - 2 * p.1 ^ 2).natAbs := Nat.pos_of_ne_zero h0
        have h4 := hC₀ _ hpos
        have h5 : ((6 * p.2 - 2 * p.1 ^ 2).natAbs : ℝ) ^ (ε / 2) ≤ (36 * (M : ℝ) ^ 2) ^ (ε / 2) :=
          Real.rpow_le_rpow (by positivity) hnat (by positivity)
        have hC₀nn : 0 ≤ C₀ := hC₀pos.le
        nlinarith
    have hsplit : (36 * (M : ℝ) ^ 2) ^ (ε / 2) = 36 ^ (ε / 2) * (M : ℝ) ^ ε := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (M : ℝ) 2]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M : ℝ))]
      congr 1
      push_cast
      ring_nf
      try ring
    have hT2le : T2 p.1 p.2 ≤ 2 * (6 * p.2 - 2 * p.1 ^ 2).natAbs.divisors.card + 1 := by
      have : T2 p.1 p.2 ≤ ((((Finset.Icc (-((6 * p.2 - 2 * p.1 ^ 2).natAbs : ℤ))
          ((6 * p.2 - 2 * p.1 ^ 2).natAbs : ℤ)).product
          (Finset.Icc (-((6 * p.2 - 2 * p.1 ^ 2).natAbs : ℤ))
            ((6 * p.2 - 2 * p.1 ^ 2).natAbs : ℤ))).filter
        (fun r : ℤ × ℤ => 3 * r.1 ^ 2 + r.2 ^ 2 = 6 * p.2 - 2 * p.1 ^ 2)).card) := hconic
      exact this.trans hrep'
    have hMε : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1r hε.le
    have hT2r : (T2 p.1 p.2 : ℝ) ≤ 2 * C₀ * 36 ^ (ε / 2) * (M : ℝ) ^ ε + 1 := by
      have htaur := htau
      rw [hsplit] at htaur
      have : (T2 p.1 p.2 : ℝ) ≤
          2 * (((6 * p.2 - 2 * p.1 ^ 2).natAbs.divisors.card : ℕ) : ℝ) + 1 := by exact_mod_cast hT2le
      linarith
    nlinarith
  have hfinal : (F.card : ℝ) ≤ (2 * C₀ * 36 ^ (ε / 2) + 1) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have h1 : (F.card : ℝ) = ∑ p ∈ W, (T2 p.1 p.2 : ℝ) * (T2 p.1 p.2 : ℝ) := by
      rw [hF]
      push_cast
      try rfl
    have h2 : (∑ p ∈ W, (T2 p.1 p.2 : ℝ) * (T2 p.1 p.2 : ℝ)) ≤
        ∑ p ∈ W, (2 * C₀ * 36 ^ (ε / 2) + 1) * (M : ℝ) ^ ε * (T2 p.1 p.2 : ℝ) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hb := hbound p hp
      have hnn : 0 ≤ (T2 p.1 p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine h1.trans_le (h2.trans ?_)
    rw [← Finset.mul_sum]
    have h3 : (∑ p ∈ W, (T2 p.1 p.2 : ℝ)) = (A.card : ℝ) ^ 3 := by
      have h4 : (∑ p ∈ W, (T2 p.1 p.2 : ℝ)) = (B.card : ℝ) := by exact_mod_cast hsumT
      rw [h4, hBcard]
      push_cast
      ring
    rw [h3]

  exact hfinal





lemma eval_quadratic (P : Polynomial ℤ) (hP : P.natDegree = 2) (x : ℤ) :
    P.eval x = P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range, hP]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp
  ring

/-- Two-parameter sixth moment for a general quadratic, conditional on the conic representation
bound. -/
theorem sparse_general_quadratic_two_param_sixth (P : Polynomial ℤ) (hP : P.natDegree = 2)
    (hrep : ∀ n : ℤ, (((Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ)).product
        (Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ))).filter
        (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + p.2 ^ 2 = n)).card ≤ 2 * n.natAbs.divisors.card + 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      (((((A.product A).product A).product (((A.product A).product A))).filter
        (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
          (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
          (P.eval z.1.1.1 + P.eval z.1.1.2 + P.eval z.1.2) =
            (P.eval z.2.1.1 + P.eval z.2.1.2 + P.eval z.2.2))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  have hc2 : P.coeff 2 ≠ 0 := by
    have h1 : P.coeff 2 = P.leadingCoeff := by
      rw [← hP]
      exact Polynomial.coeff_natDegree
    have hne : P ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hP
      omega
    have h2 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [← h1] at h2
    exact h2
  obtain ⟨C, hCpos, hC⟩ := sparse_quadratic_two_param_sixth hrep hε
  refine ⟨C, hCpos, ?_⟩
  intro M hM A hA
  have hset : ((((A.product A).product A).product (((A.product A).product A))).filter
        (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
          (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
          (P.eval z.1.1.1 + P.eval z.1.1.2 + P.eval z.1.2) =
            (P.eval z.2.1.1 + P.eval z.2.1.2 + P.eval z.2.2))) =
      ((((A.product A).product A).product (((A.product A).product A))).filter
        (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
          (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
          (z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2 ^ 2) = (z.2.1.1 ^ 2 + z.2.1.2 ^ 2 + z.2.2 ^ 2))) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hlin, hPeq⟩
      refine ⟨hz, hlin, ?_⟩
      rw [eval_quadratic P hP, eval_quadratic P hP, eval_quadratic P hP,
        eval_quadratic P hP, eval_quadratic P hP, eval_quadratic P hP] at hPeq
      have hlin' : z.1.1.1 + z.1.1.2 + z.1.2 = z.2.1.1 + z.2.1.2 + z.2.2 := hlin
      have hkey : P.coeff 2 * ((z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2 ^ 2) -
          (z.2.1.1 ^ 2 + z.2.1.2 ^ 2 + z.2.2 ^ 2)) = 0 := by
        linear_combination hPeq - P.coeff 1 * hlin'
      rcases mul_eq_zero.mp hkey with h | h
      · exact absurd h hc2
      · linarith
    · rintro ⟨hz, hlin, hsq⟩
      refine ⟨hz, hlin, ?_⟩
      rw [eval_quadratic P hP, eval_quadratic P hP, eval_quadratic P hP,
        eval_quadratic P hP, eval_quadratic P hP, eval_quadratic P hP]
      linear_combination P.coeff 2 * hsq + P.coeff 1 * hlin
  rw [hset]
  exact hC M hM A hA

end Conjectures.Goldbach.SparsePolynomialSixthMomentAux

open Conjectures.Goldbach.SparsePolynomialSixthMomentAux

/-- The sparse sixth moment for polynomials of arbitrary degree at least two. -/
theorem Conjectures.Goldbach.SparsePolynomialSixthMoment (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 6 ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.sparse_polynomial_sixth_moment P hP hε






/-- The pair-difference fibre of a polynomial of degree at least two: the number of ordered pairs
of `A` with a prescribed nonzero difference of `P`-values is at most `2 (deg P − 1) τ(|T|)`. -/
theorem Conjectures.Goldbach.PolynomialPairDifferenceFibre (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree)
    (A : Finset ℤ) {T : ℤ} (hT : T ≠ 0) :
    ((A.product A).filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = T)).card ≤
      2 * (P.natDegree - 1) * (T.natAbs.divisors).card :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.rhoG_le_tau P hP A hT

/-- The sparse fourth moment for polynomials of arbitrary degree at least two. -/
theorem Conjectures.Goldbach.SparsePolynomialFourthMoment (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 4 ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / P.natDegree) (by positivity)
  refine ⟨(P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
    ((2 * Kgen P : ℝ)) ^ (ε / P.natDegree), by positivity, ?_⟩
  intro M hM A hA
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have h := rfun_zero_bound_gen P hP hε hC₀ hM1 A hA
  have hMε : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1r hε.le
  have hK : ((2 * Kgen P * M ^ P.natDegree : ℕ) : ℝ) ^ (ε / P.natDegree) ≤
      ((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) * (M : ℝ) ^ ε := by
    have hcast : ((2 * Kgen P * M ^ P.natDegree : ℕ) : ℝ) =
        (2 * (Kgen P : ℝ)) * (M : ℝ) ^ P.natDegree := by push_cast; ring
    rw [hcast, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (M : ℝ) P.natDegree]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (M : ℝ))]
    have hexp : (P.natDegree : ℝ) * (ε / (P.natDegree : ℝ)) = ε := by
      have hne : (P.natDegree : ℝ) ≠ 0 := by
        have : 2 ≤ P.natDegree := hP
        exact_mod_cast (by omega : P.natDegree ≠ 0)
      field_simp
    rw [hexp]
  have hI : (∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 4) = (rfun P A 0 : ℝ) := by
    have h1 := integral_eZ_mul_norm_pow_four P A 0
    have h2 : (∫ α in (0 : ℝ)..1, eZ 0 α * ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ)) =
        ((∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ) := by
      have hf : (fun α : ℝ => eZ 0 α * ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ)) =
          (fun α : ℝ => ((‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ)) := by
        ext α; rw [eZ_zero, one_mul]
      rw [hf, ← intervalIntegral.integral_ofReal]
    have h3 : ((rfun P A (-0) : ℕ) : ℂ) = ((rfun P A 0 : ℝ) : ℂ) := by simp
    have h4 : ((∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 4 : ℝ) : ℂ) =
        ((rfun P A 0 : ℝ) : ℂ) := by rw [← h2, h1, h3]
    exact Complex.ofReal_inj.mp h4
  rw [hI]
  have hK2 : 2 * (P.natDegree : ℝ) * C₀ *
      ((2 * Kgen P * M ^ P.natDegree : ℕ) : ℝ) ^ (ε / P.natDegree) ≤
      2 * (P.natDegree : ℝ) * C₀ * (((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) * (M : ℝ) ^ ε) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have hbound : (rfun P A 0 : ℝ) ≤
      ((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
        (((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 2 := by
    have hpos : 0 ≤ (A.card : ℝ) ^ 2 := by positivity
    have hstep : (P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
        ((2 * Kgen P * M ^ P.natDegree : ℕ) : ℝ) ^ (ε / P.natDegree) ≤
        (P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
        (((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) * (M : ℝ) ^ ε) := by
      calc (P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
            ((2 * Kgen P * M ^ P.natDegree : ℕ) : ℝ) ^ (ε / P.natDegree)
          = 2 * (P.natDegree : ℝ) * C₀ * ((2 * Kgen P * M ^ P.natDegree : ℕ) : ℝ) ^
              (ε / P.natDegree) + (P.natDegree : ℝ) ^ 2 := by ring
        _ ≤ 2 * (P.natDegree : ℝ) * C₀ * (((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) *
              (M : ℝ) ^ ε) + (P.natDegree : ℝ) ^ 2 := add_le_add_left hK2 _
        _ = (P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
              (((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) * (M : ℝ) ^ ε) := by ring
    have hmul := mul_le_mul_of_nonneg_right hstep hpos
    exact h.trans hmul
  have hfinal : ((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
        (((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 2 ≤
      ((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
        ((2 * Kgen P : ℝ)) ^ (ε / P.natDegree)) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
    have hk : (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
        (P.natDegree : ℝ) ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
      have hpos : 0 ≤ (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by positivity
      calc (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 2
          = (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 2 * 1 := by ring
        _ ≤ (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 2 * (M : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hMε hpos
        _ = (P.natDegree : ℝ) ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by ring
    calc ((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
          (((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) * (M : ℝ) ^ ε)) * (A.card : ℝ) ^ 2
        = (P.natDegree : ℝ) ^ 2 * (A.card : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
            ((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by ring
      _ ≤ (P.natDegree : ℝ) ^ 2 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 +
          2 * (P.natDegree : ℝ) * C₀ * ((2 * Kgen P : ℝ)) ^ (ε / P.natDegree) *
            (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by linarith
      _ = ((P.natDegree : ℝ) ^ 2 + 2 * (P.natDegree : ℝ) * C₀ *
            ((2 * Kgen P : ℝ)) ^ (ε / P.natDegree)) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by ring
  exact hbound.trans hfinal


/-- For `K = 0` the triple fibre has at most `3|A|` elements (a pair of coordinates sums to the fixed
constant `-2c₂/(3c₃)`). -/
theorem Conjectures.Goldbach.CubicTripleFibreDegenerate (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℤ) (s w : ℤ) (hK : Kfib P s w = 0) :
    Tfib P A s w ≤ 3 * A.card :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.Tfib_le_of_K_zero P hP A s w hK

/-- The number of triples with `K = 0` is at most `3|A|²`. -/
theorem Conjectures.Goldbach.CubicDegenerateTriples (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℤ) :
    ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        Kfib P (z.1.1 + z.1.2 + z.2) (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = 0)).card) ≤
      3 * A.card * A.card :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.card_triples_K_zero_le P hP A


/-- Two-parameter sixth moment for a general cubic: the number of pairs of triples from `A` with equal
linear sums and equal `P`-sums is `≤ C M^ε |A|³`. -/
theorem Conjectures.Goldbach.SparseCubicTwoParamSixthMoment (P : Polynomial ℤ)
    (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      (((((A.product A).product A).product (((A.product A).product A))).filter
        (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
          (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
          (P.eval z.1.1.1 + P.eval z.1.1.2 + P.eval z.1.2) =
            (P.eval z.2.1.1 + P.eval z.2.1.2 + P.eval z.2.2))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.two_param_cubic_general P hP hε


/-- Quadratic triple fibre: the triples with prescribed `Σx = s` and `Σx² = q` inject into the
integer points of the conic `3X² + Y² = 6q − 2s²`. -/
theorem Conjectures.Goldbach.QuadraticTripleFibreConic (A : Finset ℤ) (s q : ℤ) :
    ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        (z.1.1 + z.1.2 + z.2) = s ∧ (z.1.1 ^ 2 + z.1.2 ^ 2 + z.2 ^ 2) = q)).card) ≤
      ((((Finset.Icc (-((6 * q - 2 * s ^ 2).natAbs : ℤ)) ((6 * q - 2 * s ^ 2).natAbs : ℤ)).product
          (Finset.Icc (-((6 * q - 2 * s ^ 2).natAbs : ℤ)) ((6 * q - 2 * s ^ 2).natAbs : ℤ))).filter
        (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + p.2 ^ 2 = 6 * q - 2 * s ^ 2)).card) :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.quadratic_triple_fibre_conic A s q


/-- Two-parameter sixth moment for the pure quadratic `x ↦ x²`, conditional on the classical bound
`r(n) := #{(X,Y) ∈ ℤ² : 3X² + Y² = n} ≤ 2 τ(|n|) + 1`. -/
theorem Conjectures.Goldbach.SparseQuadraticTwoParamSixthMoment
    (hrep : ∀ n : ℤ, (((Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ)).product
        (Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ))).filter
        (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + p.2 ^ 2 = n)).card ≤ 2 * n.natAbs.divisors.card + 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      (((((A.product A).product A).product (((A.product A).product A))).filter
        (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
          (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
          (z.1.1.1 ^ 2 + z.1.1.2 ^ 2 + z.1.2 ^ 2) = (z.2.1.1 ^ 2 + z.2.1.2 ^ 2 + z.2.2 ^ 2))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.sparse_quadratic_two_param_sixth hrep hε


/-- Two-parameter sixth moment for a general quadratic `P`, conditional on the conic representation
bound. -/
theorem Conjectures.Goldbach.SparseGeneralQuadraticTwoParamSixthMoment (P : Polynomial ℤ)
    (hP : P.natDegree = 2)
    (hrep : ∀ n : ℤ, (((Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ)).product
        (Finset.Icc (-(n.natAbs : ℤ)) (n.natAbs : ℤ))).filter
        (fun p : ℤ × ℤ => 3 * p.1 ^ 2 + p.2 ^ 2 = n)).card ≤ 2 * n.natAbs.divisors.card + 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      (((((A.product A).product A).product (((A.product A).product A))).filter
        (fun z : ((ℤ × ℤ) × ℤ) × ((ℤ × ℤ) × ℤ) =>
          (z.1.1.1 + z.1.1.2 + z.1.2) = (z.2.1.1 + z.2.1.2 + z.2.2) ∧
          (P.eval z.1.1.1 + P.eval z.1.1.2 + P.eval z.1.2) =
            (P.eval z.2.1.1 + P.eval z.2.1.2 + P.eval z.2.2))).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.sparse_general_quadratic_two_param_sixth
    P hP hrep hε


/-- The pair-difference fibre at `T = 0`: at most `deg P · |A|` pairs. -/
theorem Conjectures.Goldbach.PolynomialPairDifferenceZeroFibre (P : Polynomial ℤ)
    (hP : 0 < P.natDegree) (A : Finset ℤ) :
    (((A.product A).filter (fun p : ℤ × ℤ => P.eval p.1 - P.eval p.2 = 0)).card) ≤
      P.natDegree * A.card :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.rhoG_zero_le P hP A


/-- The key identity behind the cubic triple fibre: with `yᵢ = 3c₃xᵢ + c₂`, a triple with
`Σx = s` and `ΣP(x) = w` satisfies `3(y₁+y₂)(y₂+y₃)(y₃+y₁) = Kfib P s w`. -/
theorem Conjectures.Goldbach.CubicTripleIdentity (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℤ) (s w : ℤ) {z : (ℤ × ℤ) × ℤ}
    (hz : z ∈ ((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
      (z.1.1 + z.1.2 + z.2) = s ∧ (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = w)) :
    3 * ((3 * P.coeff 3 * z.1.1 + P.coeff 2) + (3 * P.coeff 3 * z.1.2 + P.coeff 2)) *
      ((3 * P.coeff 3 * z.1.2 + P.coeff 2) + (3 * P.coeff 3 * z.2 + P.coeff 2)) *
      ((3 * P.coeff 3 * z.2 + P.coeff 2) + (3 * P.coeff 3 * z.1.1 + P.coeff 2)) = Kfib P s w :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.triple_fibre_key P hP A s w hz


/-- The divisor function is `n^{o(1)}`: for every `ε > 0` there is `C > 0` with
`τ(n) ≤ C n^ε` for all `n > 0`. -/
theorem Conjectures.Goldbach.DivisorCountRpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.divisors_card_le_rpow hε


/-- On the linear slice `ldiff z = 0` the cubic difference factors. -/
theorem Conjectures.Goldbach.CubicLinearSliceFactor (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (z : (ℤ × ℤ) × (ℤ × ℤ)) (hz : ldiff z = 0) :
    (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) =
      (z.1.1 - z.1.2) * (z.2.1 - z.1.2) *
        (-(3 * P.coeff 3 * (z.1.2 + z.2.2) + 2 * P.coeff 2)) :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.hua_factor P hP z hz


/-- Cubic collisions on the linear slice with prescribed `P`-difference `l ≠ 0` number at most
`8 τ₃(|l|)`, where `τ₃` is the ordered three-fold divisor function. -/
theorem Conjectures.Goldbach.CubicLinearSliceCollision (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℤ) {l : ℤ} (hl : l ≠ 0) :
    (((A.product A).product (A.product A)).filter
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = l ∧
        (z.1.1 - z.1.2 + z.2.1 - z.2.2) = 0)).card ≤
      8 * (((((Finset.Icc 1 l.natAbs).product (Finset.Icc 1 l.natAbs)).product
        (Finset.Icc 1 l.natAbs)).filter
        (fun t : (ℕ × ℕ) × ℕ => t.1.1 * t.1.2 * t.2 = l.natAbs)).card) :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.c2_le_tau3 P hP A hl

/-- On the linear slice with `P`-difference `0` there are at most `3|A|²` cubic collisions. -/
theorem Conjectures.Goldbach.CubicLinearSliceCollisionZero (P : Polynomial ℤ)
    (hP : P.natDegree = 3) (A : Finset ℤ) :
    (((A.product A).product (A.product A)).filter
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = 0 ∧
        (z.1.1 - z.1.2 + z.2.1 - z.2.2) = 0)).card ≤ 3 * A.card ^ 2 :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.c2_zero_le P hP A


/-- The key quantity `Kfib P s w` is `O_P(M³)` on the natural range of `(s,w)`. -/
theorem Conjectures.Goldbach.CubicTripleKeyBound (P : Polynomial ℤ) (hP : P.natDegree = 3) :
    ∃ C : ℤ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ s w : ℤ, |s| ≤ 3 * (M : ℤ) →
      |w| ≤ ((3 * Conjectures.Goldbach.SparsePolynomialSixthMomentAux.Kgen P * M ^ 3 : ℕ) : ℤ) →
      |Conjectures.Goldbach.SparsePolynomialSixthMomentAux.Kfib P s w| ≤ C * (M : ℤ) ^ 3 := by
  refine ⟨(9 * |P.coeff 3| + 3 * |P.coeff 2|) ^ 3 +
    (81 * (P.coeff 3) ^ 2 * (Conjectures.Goldbach.SparsePolynomialSixthMomentAux.Kgen P : ℤ) +
      |9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2| * (9 * |P.coeff 3| + 3 * |P.coeff 2|) +
      3 * |27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
        2 * (P.coeff 2) ^ 3|), ?_, ?_⟩
  · have hc3 : P.coeff 3 ≠ 0 :=
      Conjectures.Goldbach.SparsePolynomialSixthMomentAux.coeff_three_ne_zero P hP
    have h1 : 0 < |P.coeff 3| := abs_pos.mpr hc3
    have h2 : 0 < 9 * |P.coeff 3| + 3 * |P.coeff 2| := by linarith [abs_nonneg (P.coeff 2)]
    have h3 : 0 < (9 * |P.coeff 3| + 3 * |P.coeff 2|) ^ 3 := by positivity
    have h4 : 0 ≤ 81 * (P.coeff 3) ^ 2 *
        (Conjectures.Goldbach.SparsePolynomialSixthMomentAux.Kgen P : ℤ) +
        |9 * P.coeff 3 * P.coeff 1 - 3 * (P.coeff 2) ^ 2| * (9 * |P.coeff 3| + 3 * |P.coeff 2|) +
        3 * |27 * (P.coeff 3) ^ 2 * P.coeff 0 - 9 * P.coeff 3 * P.coeff 1 * P.coeff 2 +
          2 * (P.coeff 2) ^ 3| := by positivity
    linarith
  · intro M hM s w hs hw
    exact Conjectures.Goldbach.SparsePolynomialSixthMomentAux.Kfib_abs_le P hP hM hs hw

/-- The triple fibre with prescribed linear sum and `P`-sum for a cubic polynomial, in terms of the
divisor count of `K = S³ − V`. -/
theorem Conjectures.Goldbach.CubicTripleFibre (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℤ) (s w : ℤ) (hK : Kfib P s w ≠ 0) :
    ((((A.product A).product A).filter (fun z : (ℤ × ℤ) × ℤ =>
        (z.1.1 + z.1.2 + z.2) = s ∧ (P.eval z.1.1 + P.eval z.1.2 + P.eval z.2) = w)).card) ≤
      4 * ((Kfib P s w).natAbs.divisors).card ^ 2 :=
  Conjectures.Goldbach.SparsePolynomialSixthMomentAux.cubic_triple_fibre_le P hP A s w hK
