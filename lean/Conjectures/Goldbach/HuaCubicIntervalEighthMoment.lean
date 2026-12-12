import Mathlib

namespace Conjectures.Goldbach.HuaCubicIntervalEighthMomentAux

open Complex MeasureTheory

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

theorem integral_norm_pow_eight (P : Polynomial ℤ) (A : Finset ℕ) :
    ((∫ α in (0 : ℝ)..(1 : ℝ), ‖∑ x ∈ A, eP P x α‖ ^ (8 : ℕ) : ℝ) : ℂ) =
      ((((A.product A).product (A.product A)).product
        ((A.product A).product (A.product A))).filter
        (fun z => (P.eval (z.1.1.1 : ℤ) + P.eval (z.1.2.1 : ℤ) +
          P.eval (z.2.1.1 : ℤ) + P.eval (z.2.2.1 : ℤ)) =
          (P.eval (z.1.1.2 : ℤ) + P.eval (z.1.2.2 : ℤ) +
          P.eval (z.2.1.2 : ℤ) + P.eval (z.2.2.2 : ℤ)))).card := by
  classical
  set B : Finset (ℕ × ℕ) := A.product A
  have hnorm : ∀ α : ℝ, ((‖∑ x ∈ A, eP P x α‖ ^ (8 : ℕ) : ℝ) : ℂ) =
      ∑ z ∈ (B.product B).product (B.product B),
        (eP P z.1.1.1 α * (starRingEnd ℂ) (eP P z.1.1.2 α)) *
        (eP P z.1.2.1 α * (starRingEnd ℂ) (eP P z.1.2.2 α)) *
        (eP P z.2.1.1 α * (starRingEnd ℂ) (eP P z.2.1.2 α)) *
        (eP P z.2.2.1 α * (starRingEnd ℂ) (eP P z.2.2.2 α)) := by
    intro α
    have h8 : ((‖∑ x ∈ A, eP P x α‖ ^ (8 : ℕ) : ℝ) : ℂ) =
        (((‖∑ x ∈ A, eP P x α‖ ^ 2 : ℝ) : ℂ)) ^ 4 := by push_cast; ring
    rw [h8, norm_sq_sum_eP, sum_pow_four]
  have hc : ∀ x : ℕ, Continuous (fun α : ℝ => eP P x α) := fun x =>
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcc : ∀ x : ℕ, Continuous (fun α : ℝ => (starRingEnd ℂ) (eP P x α)) := fun x =>
    Complex.continuous_conj.comp (hc x)
  have hint : ∀ z ∈ (B.product B).product (B.product B),
      IntervalIntegrable (fun α : ℝ =>
        (eP P z.1.1.1 α * (starRingEnd ℂ) (eP P z.1.1.2 α)) *
        (eP P z.1.2.1 α * (starRingEnd ℂ) (eP P z.1.2.2 α)) *
        (eP P z.2.1.1 α * (starRingEnd ℂ) (eP P z.2.1.2 α)) *
        (eP P z.2.2.1 α * (starRingEnd ℂ) (eP P z.2.2.2 α))) volume 0 1 := by
    intro z _
    apply Continuous.intervalIntegrable
    exact ((((hc _).mul (hcc _)).mul ((hc _).mul (hcc _))).mul
      ((hc _).mul (hcc _))).mul ((hc _).mul (hcc _))
  have hmain : ((∫ α in (0 : ℝ)..(1 : ℝ), ‖∑ x ∈ A, eP P x α‖ ^ (8 : ℕ) : ℝ) : ℂ) =
      ∑ z ∈ (B.product B).product (B.product B),
        ∫ α in (0 : ℝ)..(1 : ℝ),
          (eP P z.1.1.1 α * (starRingEnd ℂ) (eP P z.1.1.2 α)) *
          (eP P z.1.2.1 α * (starRingEnd ℂ) (eP P z.1.2.2 α)) *
          (eP P z.2.1.1 α * (starRingEnd ℂ) (eP P z.2.1.2 α)) *
          (eP P z.2.2.1 α * (starRingEnd ℂ) (eP P z.2.2.2 α)) := by
    have h1 : (∫ α in (0 : ℝ)..(1 : ℝ), ‖∑ x ∈ A, eP P x α‖ ^ (8 : ℕ) : ℝ) =
        ∫ α in (0 : ℝ)..(1 : ℝ),
          ((‖∑ x ∈ A, eP P x α‖ ^ (8 : ℕ) : ℝ) : ℂ) :=
      (intervalIntegral.integral_ofReal).symm
    rw [h1, intervalIntegral.integral_congr (fun α _ => hnorm α)]
    exact intervalIntegral_finset_sum _ _ (by norm_num) hint
  rw [hmain]
  have hterm : ∀ z ∈ (B.product B).product (B.product B),
      (∫ α in (0 : ℝ)..(1 : ℝ),
          (eP P z.1.1.1 α * (starRingEnd ℂ) (eP P z.1.1.2 α)) *
          (eP P z.1.2.1 α * (starRingEnd ℂ) (eP P z.1.2.2 α)) *
          (eP P z.2.1.1 α * (starRingEnd ℂ) (eP P z.2.1.2 α)) *
          (eP P z.2.2.1 α * (starRingEnd ℂ) (eP P z.2.2.2 α))) =
        if (P.eval (z.1.1.1 : ℤ) + P.eval (z.1.2.1 : ℤ) + P.eval (z.2.1.1 : ℤ) +
            P.eval (z.2.2.1 : ℤ)) =
          (P.eval (z.1.1.2 : ℤ) + P.eval (z.1.2.2 : ℤ) + P.eval (z.2.1.2 : ℤ) +
          P.eval (z.2.2.2 : ℤ)) then (1 : ℂ) else 0 := by
    intro z _
    have hexp : ∀ α : ℝ,
        (eP P z.1.1.1 α * (starRingEnd ℂ) (eP P z.1.1.2 α)) *
        (eP P z.1.2.1 α * (starRingEnd ℂ) (eP P z.1.2.2 α)) *
        (eP P z.2.1.1 α * (starRingEnd ℂ) (eP P z.2.1.2 α)) *
        (eP P z.2.2.1 α * (starRingEnd ℂ) (eP P z.2.2.2 α)) =
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I *
          ((((P.eval (z.1.1.1 : ℤ) + P.eval (z.1.2.1 : ℤ) + P.eval (z.2.1.1 : ℤ) +
            P.eval (z.2.2.1 : ℤ)) -
          (P.eval (z.1.1.2 : ℤ) + P.eval (z.1.2.2 : ℤ) + P.eval (z.2.1.2 : ℤ) +
            P.eval (z.2.2.2 : ℤ))) : ℤ) : ℂ) * (α : ℂ)) := by
      intro α
      rw [eP_mul_conj, eP_mul_conj, eP_mul_conj, eP_mul_conj]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [intervalIntegral.integral_congr (fun α _ => hexp α)]
    rw [integral_exp_two_pi_mul_I_int]
    by_cases h : (P.eval (z.1.1.1 : ℤ) + P.eval (z.1.2.1 : ℤ) + P.eval (z.2.1.1 : ℤ) +
        P.eval (z.2.2.1 : ℤ)) =
        (P.eval (z.1.1.2 : ℤ) + P.eval (z.1.2.2 : ℤ) + P.eval (z.2.1.2 : ℤ) +
        P.eval (z.2.2.2 : ℤ))
    · have hsub : (P.eval (z.1.1.1 : ℤ) + P.eval (z.1.2.1 : ℤ) + P.eval (z.2.1.1 : ℤ) +
          P.eval (z.2.2.1 : ℤ)) -
          (P.eval (z.1.1.2 : ℤ) + P.eval (z.1.2.2 : ℤ) + P.eval (z.2.1.2 : ℤ) +
          P.eval (z.2.2.2 : ℤ)) = 0 := sub_eq_zero.mpr h
      simp [hsub, h]
    · have hsub : (P.eval (z.1.1.1 : ℤ) + P.eval (z.1.2.1 : ℤ) + P.eval (z.2.1.1 : ℤ) +
          P.eval (z.2.2.1 : ℤ)) -
          (P.eval (z.1.1.2 : ℤ) + P.eval (z.1.2.2 : ℤ) + P.eval (z.2.1.2 : ℤ) +
          P.eval (z.2.2.2 : ℤ)) ≠ 0 := sub_ne_zero.mpr h
      simp [hsub, h]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_boole]

/-! ### Stage 3: Weyl differencing on the interval `Icc 1 N`. -/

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

set_option maxHeartbeats 800000 in
lemma norm_sq_Sh (P : Polynomial ℤ) (N : ℕ) (α : ℝ) (h : ℤ) :
    ((‖∑ x ∈ Ah N h, ePZ P (x + h) α * (starRingEnd ℂ) (ePZ P x α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h), eZ (ddP P h l x) α := by
  classical
  rw [norm_sq_sum]
  have hF : ∀ z : ℤ × ℤ, (ePZ P (z.1 + h) α * (starRingEnd ℂ) (ePZ P z.1 α)) *
      ((starRingEnd ℂ) (ePZ P (z.2 + h) α * (starRingEnd ℂ) (ePZ P z.2 α))) =
      eZ (ddP P h (z.1 - z.2) z.2) α := by
    intro z
    have hcc : (starRingEnd ℂ) ((starRingEnd ℂ) (ePZ P z.2 α)) = ePZ P z.2 α := by simp
    have hint : ddP P h (z.1 - z.2) z.2 =
        (P.eval (z.1 + h) - P.eval z.1) + (P.eval z.2 - P.eval (z.2 + h)) := by
      dsimp [ddP]
      ring
    rw [map_mul, hcc]
    rw [mul_comm ((starRingEnd ℂ) (ePZ P (z.2 + h) α)) (ePZ P z.2 α)]
    rw [ePZ_mul_conj, ePZ_mul_conj, ← eZ_add, hint]
  refine sum_product_eq_sum_shift (A := Ah N h) (M := (N : ℤ))
    (fun a b => (ePZ P (a + h) α * (starRingEnd ℂ) (ePZ P a α)) *
      ((starRingEnd ℂ) (ePZ P (b + h) α * (starRingEnd ℂ) (ePZ P b α))))
    (fun l x => eZ (ddP P h l x) α) ?_ ?_
  · intro l x
    rw [hF (x + l, x)]
    have hl : x + l - x = l := by ring
    rw [hl]
  · intro x hx y hy
    have hx' : x ∈ Finset.Icc (1 : ℤ) (N : ℤ) := by
      have hx'' := hx
      simp only [Ah, Finset.mem_filter, Finset.mem_Icc] at hx''
      exact Finset.mem_Icc.mpr ⟨hx''.1.1, hx''.1.2⟩
    have hy' : y ∈ Finset.Icc (1 : ℤ) (N : ℤ) := by
      have hy'' := hy
      simp only [Ah, Finset.mem_filter, Finset.mem_Icc] at hy''
      exact Finset.mem_Icc.mpr ⟨hy''.1.1, hy''.1.2⟩
    rw [Finset.mem_Icc] at hx' hy' ⊢
    omega

/-- **Weyl differencing (cubic case, interval).** -/
lemma weyl_differencing (P : Polynomial ℤ) (N : ℕ) (α : ℝ) :
    ‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 4 ≤
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) *
        ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h), (eZ (ddP P h l x) α).re := by
  classical
  set H : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  set Sh : ℤ → ℂ := fun h =>
    ∑ x ∈ Ah N h, ePZ P (x + h) α * (starRingEnd ℂ) (ePZ P x α)
  have h1 : ((‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ H, Sh h := norm_sq_interval_eq_sum_shifts P N α
  have h2 : Complex.normSq (∑ h ∈ H, Sh h) =
      ‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 4 := by
    rw [← h1, Complex.normSq_ofReal]
    ring
  have h3 := normSq_sum_le H Sh
  have h4 : ∀ h ∈ H, Complex.normSq (Sh h) =
      ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h), (eZ (ddP P h l x) α).re := by
    intro h _
    have hh := norm_sq_Sh P N α h
    have hre := congrArg Complex.re hh
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [Complex.normSq_eq_norm_sq]
    exact hre
  calc ‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 4
      = Complex.normSq (∑ h ∈ H, Sh h) := h2.symm
    _ ≤ (H.card : ℝ) * ∑ h ∈ H, Complex.normSq (Sh h) := h3
    _ = (H.card : ℝ) * ∑ h ∈ H, ∑ l ∈ H,
          ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h), (eZ (ddP P h l x) α).re := by
        refine congrArg (fun t : ℝ => (H.card : ℝ) * t) (Finset.sum_congr rfl (fun h hh => h4 h hh))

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

set_option maxHeartbeats 1600000 in
/-- **Integrated Weyl differencing**: the eighth moment is bounded by the weighted count of
four-tuples with prescribed signed sums. -/
lemma integral_norm_pow_eight_le (P : Polynomial ℤ) (N : ℕ) :
    (∫ α in (0 : ℝ)..(1 : ℝ), ‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 8) ≤
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) *
        ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
              (rfun P (Finset.Icc (1 : ℤ) (N : ℤ)) (-ddP P h l x) : ℝ) := by
  classical
  set A : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
  set H : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  set S : ℝ → ℂ := fun α => ∑ x ∈ A, ePZ P x α
  set R : ℝ → ℝ := fun α =>
    ∑ h ∈ H, ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h), (eZ (ddP P h l x) α).re
  have hS : Continuous S := continuous_sum_ePZ P A
  have hR : Continuous R := by
    refine continuous_fsum H (fun h => fun α : ℝ =>
      ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h), (eZ (ddP P h l x) α).re)
      (fun h _ => ?_)
    refine continuous_fsum H (fun l => fun α : ℝ =>
      ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h), (eZ (ddP P h l x) α).re) (fun l _ => ?_)
    refine continuous_fsum ((Ah N h).filter (fun x => x + l ∈ Ah N h))
      (fun x => fun α : ℝ => (eZ (ddP P h l x) α).re)
      (fun x _ => Complex.continuous_re.comp (continuous_eZ (ddP P h l x)))
  have hpt : ∀ α : ℝ, ‖S α‖ ^ 8 ≤ (H.card : ℝ) * (R α * ‖S α‖ ^ 4) := by
    intro α
    have hw : ‖S α‖ ^ 4 ≤ (H.card : ℝ) * R α := weyl_differencing P N α
    have hp : ‖S α‖ ^ 8 = ‖S α‖ ^ 4 * ‖S α‖ ^ 4 := by ring
    have hnonneg : 0 ≤ ‖S α‖ ^ 4 := by positivity
    rw [hp]
    calc ‖S α‖ ^ 4 * ‖S α‖ ^ 4 ≤ ((H.card : ℝ) * R α) * ‖S α‖ ^ 4 :=
          mul_le_mul_of_nonneg_right hw hnonneg
      _ = (H.card : ℝ) * (R α * ‖S α‖ ^ 4) := by ring
  have hmono : (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 8) ≤
      ∫ α in (0 : ℝ)..(1 : ℝ), (H.card : ℝ) * (R α * ‖S α‖ ^ 4) := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ (fun α _ => hpt α)
    · exact (hS.norm.pow 8).intervalIntegrable 0 1
    · exact (continuous_const.mul (hR.mul (hS.norm.pow 4))).intervalIntegrable 0 1
  have hre : ∀ α : ℝ, R α * ‖S α‖ ^ 4 =
      ((∑ h ∈ H, ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
        eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ))).re := by
    intro α
    have hRα : R α = ∑ h ∈ H, ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
        (eZ (ddP P h l x) α).re := rfl
    have h1 : (∑ h ∈ H, ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
        eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)).re =
        ∑ h ∈ H, ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          (eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)).re := by
      simp only [Complex.re_sum]
    have h2 : ∀ h ∈ H, ∀ l ∈ H, ∀ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
        (eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)).re = (eZ (ddP P h l x) α).re * ‖S α‖ ^ 4 := by
      intro h _ l _ x _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hRα, h1]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    refine Finset.sum_congr rfl (fun l hl => ?_)
    refine Finset.sum_congr rfl (fun x hx => (h2 h hh l hl x hx).symm)
  have hG : Continuous (fun α : ℝ =>
      ∑ h ∈ H, ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
        eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) := by
    refine continuous_fsum H (fun h => fun α : ℝ =>
      ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
        eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) (fun h _ => ?_)
    refine continuous_fsum H (fun l => fun α : ℝ =>
      ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
        eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) (fun l _ => ?_)
    refine continuous_fsum ((Ah N h).filter (fun x => x + l ∈ Ah N h))
      (fun x => fun α : ℝ => eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) (fun x _ => ?_)
    exact (continuous_eZ (ddP P h l x)).mul
      (Complex.continuous_ofReal.comp (hS.norm.pow 4))
  have hstep1 : (∫ α in (0 : ℝ)..(1 : ℝ), (H.card : ℝ) * (R α * ‖S α‖ ^ 4)) =
      (H.card : ℝ) * ∫ α in (0 : ℝ)..(1 : ℝ), R α * ‖S α‖ ^ 4 :=
    intervalIntegral.integral_const_mul _ _
  have hstep2 : (∫ α in (0 : ℝ)..(1 : ℝ), R α * ‖S α‖ ^ 4) =
      ∫ α in (0 : ℝ)..(1 : ℝ), (∑ h ∈ H, ∑ l ∈ H,
        ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)).re :=
    intervalIntegral.integral_congr (fun α _ => hre α)
  have hstep3 : (∫ α in (0 : ℝ)..(1 : ℝ), (∑ h ∈ H, ∑ l ∈ H,
        ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)).re) =
      (∫ α in (0 : ℝ)..(1 : ℝ), ∑ h ∈ H, ∑ l ∈ H,
        ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)).re :=
    integral_re_interval _ (by norm_num) (hG.intervalIntegrable 0 1)
  have hstep4 : (∫ α in (0 : ℝ)..(1 : ℝ), ∑ h ∈ H, ∑ l ∈ H,
        ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) =
      ∑ h ∈ H, ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
        ((rfun P A (-ddP P h l x) : ℕ) : ℂ) := by
    have hcont : ∀ h l x : ℤ,
        Continuous (fun α : ℝ => eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) := by
      intro h l x
      exact (continuous_eZ (ddP P h l x)).mul
        (Complex.continuous_ofReal.comp (hS.norm.pow 4))
    have hint : ∀ h l x : ℤ,
        IntervalIntegrable (fun α : ℝ => eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) volume 0 1 := by
      intro h l x
      exact (hcont h l x).intervalIntegrable 0 1
    have hint2 : ∀ h l : ℤ, IntervalIntegrable
        (fun α : ℝ => ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) volume 0 1 := by
      intro h l
      exact (continuous_fsum ((Ah N h).filter (fun x => x + l ∈ Ah N h))
        (fun x => fun α : ℝ => eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ))
        (fun x _ => hcont h l x)).intervalIntegrable 0 1
    have hint3 : ∀ h : ℤ, IntervalIntegrable
        (fun α : ℝ => ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) volume 0 1 := by
      intro h
      exact (continuous_fsum H
        (fun l => fun α : ℝ => ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ))
        (fun l _ => continuous_fsum ((Ah N h).filter (fun x => x + l ∈ Ah N h))
          (fun x => fun α : ℝ => eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ))
          (fun x _ => hcont h l x))).intervalIntegrable 0 1
    have hinner : ∀ h l : ℤ,
        (∫ α in (0 : ℝ)..(1 : ℝ), ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
            eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) =
        ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          ∫ α in (0 : ℝ)..(1 : ℝ), eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ) := by
      intro h l
      exact intervalIntegral_finset_sum ((Ah N h).filter (fun x => x + l ∈ Ah N h))
        (fun x => fun α : ℝ => eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ))
        (by norm_num) (fun x _ => hint h l x)
    have hmid : ∀ h : ℤ,
        (∫ α in (0 : ℝ)..(1 : ℝ), ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
            eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)) =
        ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          ∫ α in (0 : ℝ)..(1 : ℝ), eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ) := by
      intro h
      rw [intervalIntegral_finset_sum H
        (fun l => fun α : ℝ => ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ))
        (by norm_num) (fun l _ => hint2 h l)]
      exact Finset.sum_congr rfl (fun l _ => hinner h l)
    rw [intervalIntegral_finset_sum H
      (fun h => fun α : ℝ => ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
        eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ))
      (by norm_num) (fun h _ => hint3 h)]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    rw [hmid h]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    refine Finset.sum_congr rfl (fun x hx => ?_)
    exact integral_eZ_mul_norm_pow_four P A (ddP P h l x)
  calc (∫ α in (0 : ℝ)..(1 : ℝ), ‖S α‖ ^ 8)
      ≤ ∫ α in (0 : ℝ)..(1 : ℝ), (H.card : ℝ) * (R α * ‖S α‖ ^ 4) := hmono
    _ = (H.card : ℝ) * ∫ α in (0 : ℝ)..(1 : ℝ), R α * ‖S α‖ ^ 4 := hstep1
    _ = (H.card : ℝ) * (∫ α in (0 : ℝ)..(1 : ℝ), (∑ h ∈ H, ∑ l ∈ H,
          ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
            eZ (ddP P h l x) α * ((‖S α‖ ^ 4 : ℝ) : ℂ)).re) := by rw [hstep2]
    _ = (H.card : ℝ) * (∑ h ∈ H, ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          ((rfun P A (-ddP P h l x) : ℕ) : ℂ)).re := by rw [hstep3, hstep4]
    _ = (H.card : ℝ) * ∑ h ∈ H, ∑ l ∈ H, ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h),
          (rfun P A (-ddP P h l x) : ℝ) := by
        simp only [Complex.re_sum, Complex.ofReal_re, Complex.natCast_re]

/-! ### Stage 4b: counting tools (integer versions). -/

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

def Tt (N : ℕ) : Finset ((h : ℤ) × (l : ℤ) × ℤ) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).sigma (fun h => (Finset.Icc (-(N : ℤ)) (N : ℤ)).sigma
    (fun l => (Ah N h).filter (fun x => x + l ∈ Ah N h)))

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

lemma mem_Tt {N : ℕ} {t : (h : ℤ) × (l : ℤ) × ℤ} (ht : t ∈ Tt N) :
    t.1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧ t.2.1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
      t.2.2 ∈ Ah N t.1 ∧ t.2.2 + t.2.1 ∈ Ah N t.1 := by
  simp only [Tt, Finset.mem_sigma, Finset.mem_filter] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩

lemma mem_Ah {N : ℕ} {h x : ℤ} (hx : x ∈ Ah N h) :
    1 ≤ x ∧ x ≤ (N : ℤ) ∧ 1 ≤ x + h ∧ x + h ≤ (N : ℤ) := by
  have h1 := Finset.mem_filter.mp hx
  rw [Finset.mem_Icc] at h1
  rw [Finset.mem_Icc] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩

lemma ddP_natAbs_le (P : Polynomial ℤ) (hP : P.natDegree = 3) {N : ℕ} (hN : 1 ≤ N)
    {t : (h : ℤ) × (l : ℤ) × ℤ} (ht : t ∈ Tt N) :
    (ddP P t.1 t.2.1 t.2.2).natAbs ≤ 4 * KZ P * N ^ 3 := by
  obtain ⟨_, _, hx, hxl⟩ := mem_Tt ht
  obtain ⟨hx1, hx2, hxh1, hxh2⟩ := mem_Ah hx
  obtain ⟨hxl1, hxl2, hxlh1, hxlh2⟩ := mem_Ah hxl
  have h1 := eval_natAbs_le P hP hN (by omega : 1 ≤ t.2.2 + t.2.1 + t.1) (by omega)
  have h2 := eval_natAbs_le P hP hN (by omega : 1 ≤ t.2.2 + t.2.1) (by omega)
  have h3 := eval_natAbs_le P hP hN (by omega : 1 ≤ t.2.2 + t.1) (by omega)
  have h4 := eval_natAbs_le P hP hN hx1 hx2
  have hd : (ddP P t.1 t.2.1 t.2.2).natAbs ≤
      (P.eval (t.2.2 + t.2.1 + t.1)).natAbs + (P.eval (t.2.2 + t.2.1)).natAbs +
      (P.eval (t.2.2 + t.1)).natAbs + (P.eval t.2.2).natAbs := by
    dsimp [ddP]
    have a1 := Int.natAbs_add_le (P.eval (t.2.2 + t.2.1 + t.1) - P.eval (t.2.2 + t.2.1))
      (P.eval t.2.2 - P.eval (t.2.2 + t.1))
    have a2 := Int.natAbs_sub_le (P.eval (t.2.2 + t.2.1 + t.1)) (P.eval (t.2.2 + t.2.1))
    have a3 := Int.natAbs_sub_le (P.eval t.2.2) (P.eval (t.2.2 + t.1))
    omega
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

lemma injOn_snd_pair (P : Polynomial ℤ) (hP : P.natDegree = 3) {N : ℕ} {v : ℤ} :
    Set.InjOn (fun t : (h : ℤ) × (l : ℤ) × ℤ => (t.1, t.2.1))
      {t ∈ Tt N | ddP P t.1 t.2.1 t.2.2 = v ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0} := by
  intro t₁ ht₁ t₂ ht₂ h
  have ht₁' : t₁ ∈ Tt N ∧ ddP P t₁.1 t₁.2.1 t₁.2.2 = v ∧ t₁.1 ≠ 0 ∧ t₁.2.1 ≠ 0 := by
    simpa using ht₁
  have ht₂' : t₂ ∈ Tt N ∧ ddP P t₂.1 t₂.2.1 t₂.2.2 = v ∧ t₂.1 ≠ 0 ∧ t₂.2.1 ≠ 0 := by
    simpa using ht₂
  have h1 := ddP_eq_of_natDegree_eq_three P hP t₁.1 t₁.2.1 t₁.2.2
  have h2 := ddP_eq_of_natDegree_eq_three P hP t₂.1 t₂.2.1 t₂.2.2
  have hx1 := ht₁'.2.1
  have hx2 := ht₂'.2.1
  have hne1 : t₁.1 * t₁.2.1 ≠ 0 := mul_ne_zero ht₁'.2.2.1 ht₁'.2.2.2
  have hne2 : t₂.1 * t₂.2.1 ≠ 0 := mul_ne_zero ht₂'.2.2.1 ht₂'.2.2.2
  have heq1 : t₁.1 * t₁.2.1 * (6 * P.coeff 3 * t₁.2.2 + 3 * P.coeff 3 * (t₁.1 + t₁.2.1) +
      2 * P.coeff 2) = v := by rw [← h1]; exact hx1
  have heq2 : t₂.1 * t₂.2.1 * (6 * P.coeff 3 * t₂.2.2 + 3 * P.coeff 3 * (t₂.1 + t₂.2.1) +
      2 * P.coeff 2) = v := by rw [← h2]; exact hx2
  have hp : t₁.1 = t₂.1 := (Prod.ext_iff.mp h).1
  have hl : t₁.2.1 = t₂.2.1 := (Prod.ext_iff.mp h).2
  have hkey : 6 * P.coeff 3 * t₁.2.2 + 3 * P.coeff 3 * (t₁.1 + t₁.2.1) + 2 * P.coeff 2 =
      6 * P.coeff 3 * t₂.2.2 + 3 * P.coeff 3 * (t₂.1 + t₂.2.1) + 2 * P.coeff 2 := by
    have hmul : t₁.1 * t₁.2.1 * (6 * P.coeff 3 * t₁.2.2 + 3 * P.coeff 3 * (t₁.1 + t₁.2.1) +
        2 * P.coeff 2) = t₁.1 * t₁.2.1 * (6 * P.coeff 3 * t₂.2.2 + 3 * P.coeff 3 * (t₂.1 + t₂.2.1) +
        2 * P.coeff 2) := by
      rw [heq1, ← heq2, hp, hl]
    exact mul_left_cancel₀ hne1 hmul
  have hc : P.coeff 3 ≠ 0 := coeff_three_ne_zero P hP
  have hxx : 6 * P.coeff 3 * t₁.2.2 = 6 * P.coeff 3 * t₂.2.2 := by
    rw [hp, hl] at hkey
    linarith
  have h6 : (6 : ℤ) * P.coeff 3 ≠ 0 := mul_ne_zero (by decide) hc
  have hfin : t₁.2.2 = t₂.2.2 := mul_left_cancel₀ h6 hxx
  exact Sigma.ext hp (heq_of_eq (Sigma.ext hl (heq_of_eq hfin)))

lemma card_filter_ddP_eq (P : Polynomial ℤ) (hP : P.natDegree = 3) (N : ℕ) (v : ℤ) (hv : v ≠ 0) :
    ((Tt N).filter (fun t => ddP P t.1 t.2.1 t.2.2 = v)).card ≤
      4 * ((v.natAbs).divisors.card) ^ 2 := by
  classical
  set S := (Tt N).filter (fun t => ddP P t.1 t.2.1 t.2.2 = v)
  set S' := (Tt N).filter (fun t => ddP P t.1 t.2.1 t.2.2 = v ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0)
  have hsub : S ⊆ S' := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    rw [Finset.mem_filter]
    refine ⟨ht'.1, ht'.2, ?_, ?_⟩
    · intro h0
      have hdd := ddP_eq_of_natDegree_eq_three P hP t.1 t.2.1 t.2.2
      rw [h0, zero_mul] at hdd
      rw [h0] at ht'
      rw [hdd] at ht'
      simp only [zero_mul] at ht'
      exact hv ht'.2.symm
    · intro h0
      have hdd := ddP_eq_of_natDegree_eq_three P hP t.1 t.2.1 t.2.2
      rw [h0, mul_zero, zero_mul] at hdd
      rw [h0] at ht'
      rw [hdd] at ht'
      exact hv ht'.2.symm
  have hinj := injOn_snd_pair P hP (N := N) (v := v)
  have h1 : S'.card = (S'.image (fun t : (h : ℤ) × (l : ℤ) × ℤ => (t.1, t.2.1))).card :=
    (Finset.card_image_of_injOn (by simpa [S'] using hinj)).symm
  let D : Finset ℤ := (v.natAbs).divisors.image (fun d : ℕ => (d : ℤ)) ∪
    (v.natAbs).divisors.image (fun d : ℕ => -(d : ℤ))
  have hDcard : D.card ≤ 2 * (v.natAbs).divisors.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have ha : ((v.natAbs).divisors.image (fun d : ℕ => (d : ℤ))).card ≤ (v.natAbs).divisors.card :=
      Finset.card_image_le
    have hb : ((v.natAbs).divisors.image (fun d : ℕ => -(d : ℤ))).card ≤ (v.natAbs).divisors.card :=
      Finset.card_image_le
    omega
  have hmemD : ∀ d : ℤ, d ∣ v → d ≠ 0 → d ∈ D := by
    intro d hdvd hne
    rcases lt_trichotomy d 0 with hlt | heq | hgt
    · rw [Finset.mem_union]
      right
      rw [Finset.mem_image]
      refine ⟨(-d).natAbs, ?_, ?_⟩
      · rw [Nat.mem_divisors]
        exact ⟨Int.natAbs_dvd_natAbs.mpr (neg_dvd.mpr hdvd), Int.natAbs_ne_zero.mpr hv⟩
      · rw [Int.natAbs_of_nonneg (by omega)]
        ring
    · exact absurd heq hne
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_image]
      refine ⟨d.natAbs, ?_, ?_⟩
      · rw [Nat.mem_divisors]
        exact ⟨Int.natAbs_dvd_natAbs.mpr hdvd, Int.natAbs_ne_zero.mpr hv⟩
      · rw [Int.natAbs_of_nonneg (le_of_lt hgt)]
  have himg : S'.image (fun t : (h : ℤ) × (l : ℤ) × ℤ => (t.1, t.2.1)) ⊆ D.product D := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_filter.mp ht
    have hdd := ddP_eq_of_natDegree_eq_three P hP t.1 t.2.1 t.2.2
    have hmul : v = t.1 * (t.2.1 * (6 * P.coeff 3 * t.2.2 + 3 * P.coeff 3 * (t.1 + t.2.1) +
        2 * P.coeff 2)) := by rw [← ht'.2.1, hdd]; ring
    have hdvd1 : t.1 ∣ v := ⟨t.2.1 * (6 * P.coeff 3 * t.2.2 + 3 * P.coeff 3 * (t.1 + t.2.1) +
        2 * P.coeff 2), hmul⟩
    have hdvd2 : t.2.1 ∣ v := ⟨t.1 * (6 * P.coeff 3 * t.2.2 + 3 * P.coeff 3 * (t.1 + t.2.1) +
        2 * P.coeff 2), by rw [hmul]; ring⟩
    exact Finset.mem_product.mpr ⟨hmemD t.1 hdvd1 ht'.2.2.1, hmemD t.2.1 hdvd2 ht'.2.2.2⟩
  calc S.card ≤ S'.card := Finset.card_le_card hsub
    _ = (S'.image (fun t : (h : ℤ) × (l : ℤ) × ℤ => (t.1, t.2.1))).card := h1
    _ ≤ (D.product D).card := Finset.card_le_card himg
    _ = D.card * D.card := Finset.card_product D D
    _ ≤ (2 * (v.natAbs).divisors.card) * (2 * (v.natAbs).divisors.card) :=
        Nat.mul_le_mul hDcard hDcard
    _ = 4 * ((v.natAbs).divisors.card) ^ 2 := by ring

lemma card_filter_ddP_eq_zero (P : Polynomial ℤ) (hP : P.natDegree = 3) (N : ℕ) (hN : 1 ≤ N) :
    ((Tt N).filter (fun t => ddP P t.1 t.2.1 t.2.2 = 0)).card ≤ 15 * N ^ 2 := by
  classical
  set S := (Tt N).filter (fun t => ddP P t.1 t.2.1 t.2.2 = 0)
  set S1a := S.filter (fun t => t.1 = 0)
  set S1b := S.filter (fun t => t.2.1 = 0)
  set S2 := S.filter (fun t => t.1 ≠ 0 ∧ t.2.1 ≠ 0)
  have hH : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    have h1 : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, Int.toNat_natCast]
  have hA : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
    rw [Int.card_Icc]
    have h1 : (N : ℤ) + 1 - 1 = (N : ℤ) := by ring
    rw [h1, Int.toNat_natCast]
  have hS1a : S1a.card ≤ ((Finset.Icc (-(N : ℤ)) (N : ℤ)).product
      (Finset.Icc (1 : ℤ) (N : ℤ))).card := by
    refine Finset.card_le_card_of_injOn (fun t : (h : ℤ) × (l : ℤ) × ℤ => (t.2.1, t.2.2)) ?_ ?_
    · intro t ht
      have ht' := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨h1, h2, h3, h4⟩ := mem_Tt (Finset.mem_filter.mp ht'.1).1
      have hx := mem_Ah h3
      exact Finset.mem_product.mpr ⟨h2, Finset.mem_Icc.mpr ⟨hx.1, hx.2.1⟩⟩
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
      have hl : t₁.2.1 = t₂.2.1 := (Prod.ext_iff.mp h).1
      have hx : t₁.2.2 = t₂.2.2 := (Prod.ext_iff.mp h).2
      exact Sigma.ext (h1.trans h2.symm) (heq_of_eq (Sigma.ext hl (heq_of_eq hx)))
  have hS1b : S1b.card ≤ ((Finset.Icc (-(N : ℤ)) (N : ℤ)).product
      (Finset.Icc (1 : ℤ) (N : ℤ))).card := by
    refine Finset.card_le_card_of_injOn (fun t : (h : ℤ) × (l : ℤ) × ℤ => (t.1, t.2.2)) ?_ ?_
    · intro t ht
      have ht' := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨h1, h2, h3, h4⟩ := mem_Tt (Finset.mem_filter.mp ht'.1).1
      have hx := mem_Ah h3
      exact Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨hx.1, hx.2.1⟩⟩
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
      have hh : t₁.1 = t₂.1 := (Prod.ext_iff.mp h).1
      have hx : t₁.2.2 = t₂.2.2 := (Prod.ext_iff.mp h).2
      exact Sigma.ext hh (heq_of_eq (Sigma.ext (h1.trans h2.symm) (heq_of_eq hx)))
  have hS2 : S2.card ≤ ((Finset.Icc (-(N : ℤ)) (N : ℤ)).product
      (Finset.Icc (-(N : ℤ)) (N : ℤ))).card := by
    have hinj := injOn_snd_pair P hP (N := N) (v := 0)
    have hS2' : S2 = (Tt N).filter (fun t => ddP P t.1 t.2.1 t.2.2 = 0 ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0) := by
      ext t
      simp only [S2, S, Finset.mem_filter, and_assoc]
    have h1 : S2.card = (S2.image (fun t : (h : ℤ) × (l : ℤ) × ℤ => (t.1, t.2.1))).card :=
      (Finset.card_image_of_injOn (by rw [hS2']; simpa using hinj)).symm
    have himg : S2.image (fun t : (h : ℤ) × (l : ℤ) × ℤ => (t.1, t.2.1)) ⊆
        (Finset.Icc (-(N : ℤ)) (N : ℤ)).product (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      obtain ⟨h1', h2', h3', h4'⟩ := mem_Tt (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      exact Finset.mem_product.mpr ⟨h1', h2'⟩
    exact h1.trans_le (Finset.card_le_card himg)
  have hsub : S ⊆ S1a ∪ S1b ∪ S2 := by
    intro t ht
    by_cases h1 : t.1 = 0
    · rw [Finset.mem_union]
      left
      rw [Finset.mem_union]
      left
      exact Finset.mem_filter.mpr ⟨ht, h1⟩
    · by_cases h2 : t.2.1 = 0
      · rw [Finset.mem_union]
        left
        rw [Finset.mem_union]
        right
        exact Finset.mem_filter.mpr ⟨ht, h2⟩
      · rw [Finset.mem_union]
        right
        exact Finset.mem_filter.mpr ⟨ht, h1, h2⟩
  have hcard : S.card ≤ S1a.card + S1b.card + S2.card := by
    have h1 : S.card ≤ (S1a ∪ S1b ∪ S2).card := Finset.card_le_card hsub
    have h2 : (S1a ∪ S1b ∪ S2).card ≤ (S1a ∪ S1b).card + S2.card := Finset.card_union_le _ _
    have h3 : (S1a ∪ S1b).card ≤ S1a.card + S1b.card := Finset.card_union_le _ _
    omega
  have hprod1 : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).product
      (Finset.Icc (1 : ℤ) (N : ℤ))).card = (2 * N + 1) * N := by
    have h := Finset.card_product (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Finset.Icc (1 : ℤ) (N : ℤ))
    rw [hH, hA] at h
    exact h
  have hprod2 : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).product
      (Finset.Icc (-(N : ℤ)) (N : ℤ))).card = (2 * N + 1) * (2 * N + 1) := by
    have h := Finset.card_product (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (Finset.Icc (-(N : ℤ)) (N : ℤ))
    rw [hH] at h
    exact h
  nlinarith

/-! ### Stage 6: bounds for `rfun`. -/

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
lemma rfun_zero_eq_sum (P : Polynomial ℤ) (A : Finset ℤ) :
    rfun P A 0 = ∑ z ∈ A.product A, rho P A (-(P.eval z.1 - P.eval z.2)) := by
  classical
  set B := A.product A
  have h1 : rfun P A 0 = ((B ×ˢ B).filter
      (fun z : (ℤ × ℤ) × (ℤ × ℤ) =>
        (P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2) = 0)).card := rfl
  rw [h1, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have h2 : (∑ x ∈ B, if (P.eval z.1 - P.eval z.2) + (P.eval x.1 - P.eval x.2) = 0 then 1 else 0) =
      (B.filter (fun x : ℤ × ℤ => P.eval x.1 - P.eval x.2 = -(P.eval z.1 - P.eval z.2))).card := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1, by linarith [h.2]⟩
    · intro h
      exact ⟨h.1, by linarith [h.2]⟩
  rw [h2]
  rfl

lemma rfun_zero_le (P : Polynomial ℤ) (hP : P.natDegree = 3) (N : ℕ) (hN : 1 ≤ N)
    {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ v : ℤ, v ≠ 0 → v.natAbs ≤ 2 * KZ P * N ^ 3 →
      (rho P (Finset.Icc (1 : ℤ) (N : ℤ)) v : ℝ) ≤ M) :
    (rfun P (Finset.Icc (1 : ℤ) (N : ℤ)) 0 : ℝ) ≤ 9 * (N : ℝ) ^ 2 + M * (N : ℝ) ^ 2 := by
  classical
  set A : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
  set B := A.product A
  have hA : A.card = N := by
    rw [Int.card_Icc]
    have h1 : (N : ℤ) + 1 - 1 = (N : ℤ) := by ring
    rw [h1, Int.toNat_natCast]
  have hB : B.card = N ^ 2 := by
    calc B.card = A.card * A.card := Finset.card_product A A
      _ = N * N := by rw [hA]
      _ = N ^ 2 := by ring
  have hsum := rfun_zero_eq_sum P A
  have hsplit : (∑ z ∈ B, rho P A (-(P.eval z.1 - P.eval z.2))) =
      (∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = 0),
        rho P A (-(P.eval z.1 - P.eval z.2))) +
      (∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0),
        rho P A (-(P.eval z.1 - P.eval z.2))) :=
    (Finset.sum_filter_add_sum_filter_not B (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = 0)
      (fun z => rho P A (-(P.eval z.1 - P.eval z.2)))).symm
  have hfirst : (∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = 0),
      rho P A (-(P.eval z.1 - P.eval z.2))) = rho P A 0 * rho P A 0 := by
    have h0 : ∀ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = 0),
        rho P A (-(P.eval z.1 - P.eval z.2)) = rho P A 0 := by
      intro z hz
      rw [(Finset.mem_filter.mp hz).2, neg_zero]
    rw [Finset.sum_congr rfl h0, Finset.sum_const]
    have hcard : (B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = 0)).card = rho P A 0 := rfl
    rw [hcard, nsmul_eq_mul]
    rfl
  have hsecond : (∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0),
      (rho P A (-(P.eval z.1 - P.eval z.2)) : ℝ)) ≤ M * (N : ℝ) ^ 2 := by
    have hterm : ∀ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0),
        (rho P A (-(P.eval z.1 - P.eval z.2)) : ℝ) ≤ M := by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hne : P.eval z.1 - P.eval z.2 ≠ 0 := hz'.2
      have hmem := Finset.mem_product.mp hz'.1
      have ha := Finset.mem_Icc.mp hmem.1
      have hb := Finset.mem_Icc.mp hmem.2
      have hbound := eval_sub_natAbs_le P hP hN ha.1 ha.2 hb.1 hb.2
      have hneg : -(P.eval z.1 - P.eval z.2) ≠ 0 := neg_ne_zero.mpr hne
      have hnat : (-(P.eval z.1 - P.eval z.2)).natAbs = (P.eval z.1 - P.eval z.2).natAbs :=
        Int.natAbs_neg _
      have hle : (-(P.eval z.1 - P.eval z.2)).natAbs ≤ 2 * KZ P * N ^ 3 := by
        rw [hnat]
        exact hbound
      exact hρ (-(P.eval z.1 - P.eval z.2)) hneg hle
    have h1 : (∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0),
        (rho P A (-(P.eval z.1 - P.eval z.2)) : ℝ)) ≤
        ∑ _z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0), M :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ((B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0)).card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hc := Finset.card_le_card
        (Finset.filter_subset (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0) B)
      rw [hB] at hc
      exact_mod_cast hc
    calc (∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0),
          (rho P A (-(P.eval z.1 - P.eval z.2)) : ℝ))
        ≤ ((B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0)).card : ℝ) * M := h1
      _ ≤ (N : ℝ) ^ 2 * M := by nlinarith
      _ = M * (N : ℝ) ^ 2 := by ring
  have hρ0 : (rho P A 0 : ℝ) ≤ 3 * (N : ℝ) := by
    have h1 := rho_zero_le P hP A
    rw [hA] at h1
    exact_mod_cast h1
  have hmain : (rfun P A 0 : ℝ) =
      ((∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = 0),
        rho P A (-(P.eval z.1 - P.eval z.2)) : ℕ) : ℝ) +
      ((∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0),
        rho P A (-(P.eval z.1 - P.eval z.2)) : ℕ) : ℝ) := by
    rw [hsum, hsplit, Nat.cast_add]
  have hfirstR : ((∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 = 0),
      rho P A (-(P.eval z.1 - P.eval z.2)) : ℕ) : ℝ) = (rho P A 0 : ℝ) * (rho P A 0 : ℝ) := by
    rw [hfirst, Nat.cast_mul]
  have hsecondR : ((∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0),
      rho P A (-(P.eval z.1 - P.eval z.2)) : ℕ) : ℝ) ≤ M * (N : ℝ) ^ 2 := by
    have hcast : ((∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0),
        rho P A (-(P.eval z.1 - P.eval z.2)) : ℕ) : ℝ) =
        ∑ z ∈ B.filter (fun z : ℤ × ℤ => P.eval z.1 - P.eval z.2 ≠ 0),
          (rho P A (-(P.eval z.1 - P.eval z.2)) : ℝ) := by
      simp only [Nat.cast_sum]
    rw [hcast]
    exact hsecond
  rw [hmain, hfirstR]
  nlinarith

/-! ### Stage 7: assembling the counting bound. -/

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

set_option maxHeartbeats 3200000 in
theorem hua_cubic (P : Polynomial ℤ) (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∫ α in (0 : ℝ)..(1 : ℝ), ‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 8) ≤
        C * (N : ℝ) ^ (5 + ε) := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := divisors_card_le_rpow (ε := ε / 6) (by linarith)
  set ε' : ℝ := ε / 6
  have hε' : 0 < ε' := by positivity
  set a : ℝ := 4 * (KZ P : ℝ)
  have ha : 0 ≤ a := by positivity
  refine ⟨3 * (135 + 90 * C₀ * a ^ ε' + 4 * C₀ ^ 2 * a ^ (2 * ε')), by positivity, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  set A : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
  set VN : ℕ := 4 * KZ P * N ^ 3
  set V : ℤ := (VN : ℤ)
  set VR : ℝ := (VN : ℝ)
  have hVR : VR = a * (N : ℝ) ^ 3 := by
    dsimp [VR, VN, a]
    push_cast
    ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have h6 : 6 * ε' = ε := by dsimp [ε']; ring
  have hVR2 : VR ^ (2 * ε') = a ^ (2 * ε') * (N : ℝ) ^ ε := by
    rw [hVR, Real.mul_rpow ha (by positivity)]
    have h1 : ((N : ℝ) ^ 3) ^ (2 * ε') = (N : ℝ) ^ (3 * (2 * ε')) := by
      rw [← Real.rpow_natCast]
      exact rpow_rpow_mul (N : ℝ) (by positivity) 3 (2 * ε')
    rw [h1, show 3 * (2 * ε') = ε by linarith]
  have hVR1 : VR ^ ε' = a ^ ε' * (N : ℝ) ^ (3 * ε') := by
    rw [hVR, Real.mul_rpow ha (by positivity)]
    have h1 : ((N : ℝ) ^ 3) ^ ε' = (N : ℝ) ^ (3 * ε') := by
      rw [← Real.rpow_natCast]
      exact rpow_rpow_mul (N : ℝ) (by positivity) 3 ε'
    rw [h1]
  have hN3 : (N : ℝ) ^ (3 * ε') ≤ (N : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hNN (by linarith)
  have hA : A.card = N := by
    rw [Int.card_Icc]
    have h1 : (N : ℤ) + 1 - 1 = (N : ℤ) := by ring
    rw [h1, Int.toNat_natCast]
  have hB : (A.product A).card = N ^ 2 := by
    calc (A.product A).card = A.card * A.card := Finset.card_product A A
      _ = N * N := by rw [hA]
      _ = N ^ 2 := by ring
  -- regroup the triple sum by the value of the second difference
  have hdd : ∀ t ∈ Tt N, (ddP P t.1 t.2.1 t.2.2).natAbs ≤ VN := fun t ht =>
    ddP_natAbs_le P hP hN1 ht
  have hφ : ∀ t ∈ Tt N, ddP P t.1 t.2.1 t.2.2 ∈ Finset.Icc (-V) V := by
    intro t ht
    have h1 := hdd t ht
    rw [Finset.mem_Icc]
    omega
  have hreg : (∑ t ∈ Tt N, (rfun P A (-ddP P t.1 t.2.1 t.2.2) : ℝ)) =
      ∑ v ∈ Finset.Icc (-V) V, (((Tt N).filter
        (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = v)).card : ℝ) *
        (rfun P A (-v) : ℝ) :=
    sum_comp_eq_sum_fiber (Tt N) (Finset.Icc (-V) V)
      (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2)
      (fun v => (rfun P A (-v) : ℝ)) hφ
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-V) V := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsplit : (∑ v ∈ Finset.Icc (-V) V, (((Tt N).filter
        (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = v)).card : ℝ) *
        (rfun P A (-v) : ℝ)) =
      (((Tt N).filter (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = 0)).card : ℝ) *
        (rfun P A 0 : ℝ) +
      ∑ v ∈ (Finset.Icc (-V) V).erase 0, (((Tt N).filter
        (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = v)).card : ℝ) *
        (rfun P A (-v) : ℝ) := by
    rw [← Finset.add_sum_erase _ _ h0mem]
    simp only [neg_zero]
  -- the `v = 0` part
  have hc0 : (((Tt N).filter
      (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = 0)).card : ℝ) ≤ 15 * (N : ℝ) ^ 2 := by
    exact_mod_cast card_filter_ddP_eq_zero P hP N hN1
  have hr0 : (rfun P A 0 : ℝ) ≤ 9 * (N : ℝ) ^ 2 + (6 * C₀ * VR ^ ε') * (N : ℝ) ^ 2 := by
    refine rfun_zero_le P hP N hN1 (by positivity) ?_
    intro v hv hvn
    have h1 := rho_le_of_ne_zero P hP A hv
    have h2 : (v.natAbs.divisors.card : ℝ) ≤ C₀ * (v.natAbs : ℝ) ^ ε' :=
      hC₀ v.natAbs (Int.natAbs_pos.mpr hv)
    have h3 : (v.natAbs : ℝ) ^ ε' ≤ VR ^ ε' := by
      apply Real.rpow_le_rpow (by positivity)
      · have h4 : (v.natAbs : ℝ) ≤ 2 * (KZ P : ℝ) * (N : ℝ) ^ 3 := by exact_mod_cast hvn
        have h5 : VR = 4 * (KZ P : ℝ) * (N : ℝ) ^ 3 := by
          dsimp [VR, VN]
          push_cast
          ring
        linarith
      · positivity
    have h4 : (rho P A v : ℝ) ≤ 6 * ((v.natAbs).divisors.card : ℝ) := by
      have h1' : rho P A v ≤ 6 * (v.natAbs).divisors.card := by
        have h5 : 3 * (2 * (v.natAbs).divisors.card) = 6 * (v.natAbs).divisors.card := by ring
        rw [h5] at h1
        exact h1
      exact_mod_cast h1'
    calc (rho P A v : ℝ) ≤ 6 * ((v.natAbs).divisors.card : ℝ) := h4
      _ ≤ 6 * (C₀ * (v.natAbs : ℝ) ^ ε') := by nlinarith
      _ ≤ 6 * (C₀ * VR ^ ε') := by nlinarith
      _ = 6 * C₀ * VR ^ ε' := by ring
  -- the `v ≠ 0` part
  have hVboundN : ∀ z ∈ (A.product A).product (A.product A),
      ((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs ≤ VN := by
    intro z hz
    have hz' := Finset.mem_product.mp hz
    have h1 := Finset.mem_product.mp hz'.1
    have h2 := Finset.mem_product.mp hz'.2
    have ha' := Finset.mem_Icc.mp h1.1
    have hb' := Finset.mem_Icc.mp h1.2
    have hc' := Finset.mem_Icc.mp h2.1
    have hd' := Finset.mem_Icc.mp h2.2
    have e1 := eval_sub_natAbs_le P hP hN1 ha'.1 ha'.2 hb'.1 hb'.2
    have e2 := eval_sub_natAbs_le P hP hN1 hc'.1 hc'.2 hd'.1 hd'.2
    have e3 := Int.natAbs_add_le (P.eval z.1.1 - P.eval z.1.2) (P.eval z.2.1 - P.eval z.2.2)
    dsimp [VN]
    linarith
  have hVbound : ∀ z ∈ (A.product A).product (A.product A),
      (((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs : ℤ) ≤ V := by
    intro z hz
    have h1 := hVboundN z hz
    have h2 : (((P.eval z.1.1 - P.eval z.1.2) + (P.eval z.2.1 - P.eval z.2.2)).natAbs : ℤ) ≤
        (VN : ℤ) := by exact_mod_cast h1
    exact h2
  have hsumr : (∑ w ∈ Finset.Icc (-V) V, (rfun P A w : ℝ)) = (N : ℝ) ^ 4 := by
    rw [sum_rfun_eq P A V hVbound, hB]
    push_cast
    ring
  have herase : (∑ v ∈ (Finset.Icc (-V) V).erase 0, (((Tt N).filter
        (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = v)).card : ℝ) *
        (rfun P A (-v) : ℝ)) ≤ (4 * C₀ ^ 2 * VR ^ (2 * ε')) * (N : ℝ) ^ 4 := by
    have hterm : ∀ v ∈ (Finset.Icc (-V) V).erase 0, (((Tt N).filter
        (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = v)).card : ℝ) *
        (rfun P A (-v) : ℝ) ≤ (4 * C₀ ^ 2 * VR ^ (2 * ε')) * (rfun P A (-v) : ℝ) := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      have hvIcc : v ∈ Finset.Icc (-V) V := (Finset.mem_erase.mp hv).2
      have hvn : v.natAbs ≤ VN := by
        rw [Finset.mem_Icc] at hvIcc
        omega
      have h1 := card_filter_ddP_eq P hP N v hv0
      have h2 : ((v.natAbs).divisors.card : ℝ) ^ 2 ≤ C₀ ^ 2 * VR ^ (2 * ε') :=
        tau_sq_le hε' hC₀ (Int.natAbs_pos.mpr hv0) (by positivity) (by
          dsimp [VR, VN]
          exact_mod_cast hvn)
      have h3 : (((Tt N).filter
          (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = v)).card : ℝ) ≤
          4 * ((v.natAbs).divisors.card : ℝ) ^ 2 := by exact_mod_cast h1
      have h4 : 0 ≤ (rfun P A (-v) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (by nlinarith) h4
    have h1 : (∑ v ∈ (Finset.Icc (-V) V).erase 0, (((Tt N).filter
        (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = v)).card : ℝ) *
        (rfun P A (-v) : ℝ)) ≤
        ∑ v ∈ (Finset.Icc (-V) V).erase 0, (4 * C₀ ^ 2 * VR ^ (2 * ε')) * (rfun P A (-v) : ℝ) :=
      Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at h1
    have hsum1 : (∑ v ∈ (Finset.Icc (-V) V).erase 0, (rfun P A (-v) : ℝ)) =
        ∑ w ∈ ((Finset.Icc (-V) V).erase 0).image (fun v : ℤ => -v), (rfun P A w : ℝ) := by
      rw [Finset.sum_image]
      intro x _ y _ h
      exact neg_injective h
    have himg : ((Finset.Icc (-V) V).erase 0).image (fun v : ℤ => -v) ⊆ Finset.Icc (-V) V := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      have hvIcc := (Finset.mem_erase.mp hv).2
      rw [Finset.mem_Icc] at hvIcc ⊢
      omega
    have hsum2 : (∑ w ∈ ((Finset.Icc (-V) V).erase 0).image (fun v : ℤ => -v),
        (rfun P A w : ℝ)) ≤ ∑ w ∈ Finset.Icc (-V) V, (rfun P A w : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg (fun w _ _ => Nat.cast_nonneg _)
    have hfac : 0 ≤ 4 * C₀ ^ 2 * VR ^ (2 * ε') := by positivity
    calc (∑ v ∈ (Finset.Icc (-V) V).erase 0, (((Tt N).filter
          (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = v)).card : ℝ) *
          (rfun P A (-v) : ℝ))
        ≤ (4 * C₀ ^ 2 * VR ^ (2 * ε')) *
            ∑ v ∈ (Finset.Icc (-V) V).erase 0, (rfun P A (-v) : ℝ) := h1
      _ = (4 * C₀ ^ 2 * VR ^ (2 * ε')) *
            ∑ w ∈ ((Finset.Icc (-V) V).erase 0).image (fun v : ℤ => -v),
              (rfun P A w : ℝ) := by rw [hsum1]
      _ ≤ (4 * C₀ ^ 2 * VR ^ (2 * ε')) * ∑ w ∈ Finset.Icc (-V) V, (rfun P A w : ℝ) :=
          mul_le_mul_of_nonneg_left hsum2 hfac
      _ = (4 * C₀ ^ 2 * VR ^ (2 * ε')) * (N : ℝ) ^ 4 := by rw [hsumr]
  -- combine
  have htotal : (∑ t ∈ Tt N, (rfun P A (-ddP P t.1 t.2.1 t.2.2) : ℝ)) ≤
      15 * (N : ℝ) ^ 2 * (9 * (N : ℝ) ^ 2 + (6 * C₀ * VR ^ ε') * (N : ℝ) ^ 2) +
      (4 * C₀ ^ 2 * VR ^ (2 * ε')) * (N : ℝ) ^ 4 := by
    rw [hreg, hsplit]
    have h1 : (((Tt N).filter
        (fun t : (h : ℤ) × (l : ℤ) × ℤ => ddP P t.1 t.2.1 t.2.2 = 0)).card : ℝ) *
        (rfun P A 0 : ℝ) ≤ 15 * (N : ℝ) ^ 2 * (9 * (N : ℝ) ^ 2 + (6 * C₀ * VR ^ ε') * (N : ℝ) ^ 2) :=
      mul_le_mul hc0 hr0 (by positivity) (by positivity)
    linarith
  have hN4 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 + ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hNN (by push_cast; linarith)
  have hA6 : (N : ℝ) ^ ε * (N : ℝ) ^ 4 = (N : ℝ) ^ (4 + ε) := by
    have h1 : (N : ℝ) ^ (4 + ε) = (N : ℝ) ^ ε * (N : ℝ) ^ ((4 : ℕ) : ℝ) := by
      rw [show (4 : ℝ) + ε = ε + ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hNpos]
    rw [h1, Real.rpow_natCast]
  have htotal' : (∑ t ∈ Tt N, (rfun P A (-ddP P t.1 t.2.1 t.2.2) : ℝ)) ≤
      (135 + 90 * C₀ * a ^ ε' + 4 * C₀ ^ 2 * a ^ (2 * ε')) * (N : ℝ) ^ (4 + ε) := by
    have hA1 : (6 * C₀ * VR ^ ε') * (N : ℝ) ^ 2 ≤ (6 * C₀ * a ^ ε' * (N : ℝ) ^ ε) * (N : ℝ) ^ 2 := by
      rw [hVR1]
      have h5 : 0 ≤ 6 * C₀ * a ^ ε' := by positivity
      have h6' : (6 * C₀ * a ^ ε') * (N : ℝ) ^ (3 * ε') ≤ (6 * C₀ * a ^ ε') * (N : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hN3 h5
      nlinarith
    have hA2 : (4 * C₀ ^ 2 * VR ^ (2 * ε')) * (N : ℝ) ^ 4 =
        (4 * C₀ ^ 2 * a ^ (2 * ε')) * ((N : ℝ) ^ ε * (N : ℝ) ^ 4) := by
      rw [hVR2]
      ring
    calc (∑ t ∈ Tt N, (rfun P A (-ddP P t.1 t.2.1 t.2.2) : ℝ))
        ≤ 15 * (N : ℝ) ^ 2 * (9 * (N : ℝ) ^ 2 + (6 * C₀ * VR ^ ε') * (N : ℝ) ^ 2) +
            (4 * C₀ ^ 2 * VR ^ (2 * ε')) * (N : ℝ) ^ 4 := htotal
      _ ≤ 15 * (N : ℝ) ^ 2 * (9 * (N : ℝ) ^ 2 + (6 * C₀ * a ^ ε' * (N : ℝ) ^ ε) * (N : ℝ) ^ 2) +
            (4 * C₀ ^ 2 * a ^ (2 * ε')) * ((N : ℝ) ^ ε * (N : ℝ) ^ 4) := by
          have h7 := mul_le_mul_of_nonneg_left hA1 (by positivity : (0 : ℝ) ≤ 15 * (N : ℝ) ^ 2)
          linarith
      _ = 135 * (N : ℝ) ^ 4 + (90 * C₀ * a ^ ε') * ((N : ℝ) ^ ε * (N : ℝ) ^ 4) +
            (4 * C₀ ^ 2 * a ^ (2 * ε')) * ((N : ℝ) ^ ε * (N : ℝ) ^ 4) := by ring
      _ ≤ 135 * (N : ℝ) ^ (4 + ε) + (90 * C₀ * a ^ ε') * (N : ℝ) ^ (4 + ε) +
            (4 * C₀ ^ 2 * a ^ (2 * ε')) * (N : ℝ) ^ (4 + ε) := by
          rw [hA6]
          have h8 := mul_le_mul_of_nonneg_left hN4 (by norm_num : (0 : ℝ) ≤ 135)
          linarith
      _ = (135 + 90 * C₀ * a ^ ε' + 4 * C₀ ^ 2 * a ^ (2 * ε')) * (N : ℝ) ^ (4 + ε) := by ring
  -- the integrated inequality
  have hint := integral_norm_pow_eight_le P N
  have hH : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    have h1 : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, Int.toNat_natCast]
  have hHle : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) ≤ 3 * (N : ℝ) := by
    rw [hH]
    exact_mod_cast (by omega : 2 * N + 1 ≤ 3 * N)
  have hN5 : (N : ℝ) ^ (4 + ε) ≤ (N : ℝ) ^ (5 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hNN (by linarith)
  have hN5' : (N : ℝ) * (N : ℝ) ^ (4 + ε) = (N : ℝ) ^ (5 + ε) := by
    rw [show (5 : ℝ) + ε = 1 + (4 + ε) by ring]
    conv_rhs => rw [Real.rpow_add hNpos, Real.rpow_one]
  have hTt : (∑ t ∈ Tt N, (rfun P A (-ddP P t.1 t.2.1 t.2.2) : ℝ)) =
      ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ∑ x ∈ (Ah N h).filter (fun x => x + l ∈ Ah N h), (rfun P A (-ddP P h l x) : ℝ) := by
    rw [show Tt N = (Finset.Icc (-(N : ℤ)) (N : ℤ)).sigma (fun h =>
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).sigma (fun l =>
        (Ah N h).filter (fun x => x + l ∈ Ah N h))) from rfl]
    simp only [Finset.sum_sigma]
  calc (∫ α in (0 : ℝ)..(1 : ℝ), ‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 8)
      ≤ ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) *
          ∑ t ∈ Tt N, (rfun P (Finset.Icc (1 : ℤ) (N : ℤ)) (-ddP P t.1 t.2.1 t.2.2) : ℝ) := by
        rw [hTt]
        exact hint
    _ ≤ (3 * (N : ℝ)) *
          ((135 + 90 * C₀ * a ^ ε' + 4 * C₀ ^ 2 * a ^ (2 * ε')) * (N : ℝ) ^ (4 + ε)) := by
        refine mul_le_mul hHle htotal' (by positivity) (by positivity)
    _ = (3 * (135 + 90 * C₀ * a ^ ε' + 4 * C₀ ^ 2 * a ^ (2 * ε'))) *
          ((N : ℝ) * (N : ℝ) ^ (4 + ε)) := by ring
    _ = (3 * (135 + 90 * C₀ * a ^ ε' + 4 * C₀ ^ 2 * a ^ (2 * ε'))) * (N : ℝ) ^ (5 + ε) := by
        rw [hN5']

end Conjectures.Goldbach.HuaCubicIntervalEighthMomentAux

open Conjectures.Goldbach.HuaCubicIntervalEighthMomentAux

/-- HuaCubicIntervalEighthMoment -/
theorem Conjectures.Goldbach.HuaCubicIntervalEighthMoment (P : Polynomial ℤ) (hP : P.natDegree = 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∫ α in (0 : ℝ)..(1 : ℝ), ‖∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), ePZ P x α‖ ^ 8) ≤
        C * (N : ℝ) ^ (5 + ε):=
  Conjectures.Goldbach.HuaCubicIntervalEighthMomentAux.hua_cubic P hP hε
