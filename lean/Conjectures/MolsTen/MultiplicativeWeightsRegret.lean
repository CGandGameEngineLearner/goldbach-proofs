import Mathlib

theorem Conjectures.MolsTen.MultiplicativeWeightsRegret : ∀ (n T : ℕ) (ε : ℝ) (ℓ : ℕ → Fin n → Bool) (w : ℕ → Fin n → ℝ), 0 < ε → ε < 1 → (∀ i, w 0 i = 1) → (∀ t i, w (t + 1) i = w t i * (if ℓ t i then 1 - ε else 1)) → ∀ i : Fin n, ε * ∑ t ∈ Finset.range T, (∑ j, w t j * (if ℓ t j then 1 else 0)) / (∑ j, w t j) ≤ Real.log n - (∑ t ∈ Finset.range T, (if ℓ t i then (1 : ℝ) else 0)) * Real.log (1 - ε) := by
  intro n T ε ℓ w hε0 hε1 hw0 hstep i
  have hwpos : ∀ t j, 0 < w t j := by
    intro t
    induction t with
    | zero => intro j; rw [hw0 j]; exact one_pos
    | succ t ih =>
      intro j
      rw [hstep t j]
      apply mul_pos (ih j)
      by_cases h : ℓ t j <;> simp [h, sub_pos.mpr hε1]
  set Φ : ℕ → ℝ := fun t => ∑ j, w t j with hΦ
  set F : ℕ → ℝ := fun t => (∑ j, w t j * (if ℓ t j then 1 else 0)) / Φ t with hF
  have hΦpos : ∀ t, 0 < Φ t :=
    fun t => Finset.sum_pos (fun j _ => hwpos t j) ⟨i, Finset.mem_univ i⟩
  have hFbounds : ∀ t, 0 ≤ F t ∧ F t ≤ 1 := by
    intro t
    have hnum_nonneg : 0 ≤ ∑ j, w t j * (if ℓ t j then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun j _ => by
        by_cases h : ℓ t j <;> simp [h, (hwpos t j).le])
    have hnum_le : ∑ j, w t j * (if ℓ t j then (1 : ℝ) else 0) ≤ Φ t :=
      Finset.sum_le_sum (fun j _ => by
        by_cases h : ℓ t j <;> simp [h, (hwpos t j).le])
    constructor
    · exact div_nonneg hnum_nonneg (hΦpos t).le
    · rw [hF]
      exact (div_le_one (hΦpos t)).mpr hnum_le
  have hΦstep : ∀ t, Φ (t + 1) = Φ t * (1 - ε * F t) := by
    intro t
    have hsum : Φ (t + 1) = Φ t - ε * ∑ j, w t j * (if ℓ t j then (1 : ℝ) else 0) := by
      rw [hΦ]
      simp only []
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [hstep t j]
        by_cases h : ℓ t j <;> simp [h] <;> ring)
    rw [hsum, hF]
    have hΦne : Φ t ≠ 0 := ne_of_gt (hΦpos t)
    field_simp
  have hlogstep : ∀ t, Real.log (Φ (t + 1)) ≤ Real.log (Φ t) - ε * F t := by
    intro t
    obtain ⟨hF0, hF1⟩ := hFbounds t
    have hεF : ε * F t < 1 := by
      calc ε * F t ≤ ε * 1 := by
            apply mul_le_mul_of_nonneg_left hF1 hε0.le
        _ < 1 := by simpa using hε1
    have hfactor : 0 < 1 - ε * F t := by linarith
    rw [hΦstep t, Real.log_mul (ne_of_gt (hΦpos t)) (ne_of_gt hfactor)]
    have hlogle : Real.log (1 - ε * F t) ≤ -(ε * F t) := by
      have h := Real.log_le_sub_one_of_pos hfactor
      linarith [h]
    linarith [hlogle]
  have htelescope : ∀ T' : ℕ, Real.log (Φ T') + ε * ∑ t ∈ Finset.range T', F t ≤
      Real.log n := by
    intro T'
    induction T' with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      have hΦ0 : Φ 0 = n := by
        rw [hΦ]
        simp [hw0]
      rw [hΦ0]
    | succ T' ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h := hlogstep T'
      linarith [ih, h]
  have hwT : w T i = (1 - ε) ^ (∑ t ∈ Finset.range T, (if ℓ t i then 1 else 0)) := by
    induction T with
    | zero => simp [hw0 i]
    | succ T ih =>
      rw [Finset.sum_range_succ, hstep T i, ih]
      by_cases h : ℓ T i <;> simp [h, pow_succ] <;> ring
  have hΦlower : Real.log ((1 - ε) ^
        (∑ t ∈ Finset.range T, (if ℓ t i then 1 else 0))) ≤ Real.log (Φ T) := by
    apply Real.log_le_log (pow_pos (sub_pos.mpr hε1) _)
    rw [← hwT, hΦ]
    exact Finset.single_le_sum (fun j _ => (hwpos T j).le) (Finset.mem_univ i)
  rw [Real.log_pow] at hΦlower
  have hcast : ((∑ t ∈ Finset.range T, (if ℓ t i then 1 else 0) : ℕ) : ℝ) =
      ∑ t ∈ Finset.range T, (if ℓ t i then (1 : ℝ) else 0) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => by by_cases h : ℓ t i <;> simp [h])
  have htele := htelescope T
  have hsumF : ∑ t ∈ Finset.range T, F t =
      ∑ t ∈ Finset.range T, (∑ j, w t j * (if ℓ t j then (1 : ℝ) else 0)) / (∑ j, w t j) :=
    Finset.sum_congr rfl (fun t _ => rfl)
  rw [hsumF] at htele
  rw [hcast] at hΦlower
  linarith [htele, hΦlower]
