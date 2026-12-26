import Mathlib

theorem Conjectures.MolsTen.BlahutArimotoRateDistortionCertificate : ∀ (m n : ℕ) (p : Fin m → ℝ) (W : Fin m → Fin n → ℝ) (q : Fin n → ℝ), (∀ i, 0 < p i) → (∑ i, p i = 1) → (∀ i j, 0 < W i j) → (∀ i, ∑ j, W i j = 1) → (∀ j, 0 < q j) → (∑ j, q j = 1) → ∑ i, p i * (∑ j, W i j * Real.log (W i j / ∑ k, p k * W k j)) ≤ ∑ i, p i * (∑ j, W i j * Real.log (W i j / q j)) := by
  intro m n p W q hp hpsum hW hWsum hq hqsum
  set r : Fin n → ℝ := fun j => ∑ k, p k * W k j with hr
  have hr_nonneg : ∀ j, 0 ≤ r j := by
    intro j
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (hp k).le (hW k j).le
  have hr_sum : ∑ j, r j = 1 := by
    calc ∑ j, r j = ∑ j, ∑ k, p k * W k j := rfl
      _ = ∑ k, ∑ j, p k * W k j := Finset.sum_comm
      _ = ∑ k, p k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [← Finset.mul_sum, hWsum k, mul_one]
      _ = 1 := hpsum
  have hgibbs : ∀ j, r j - q j ≤ r j * Real.log (r j / q j) := by
    intro j
    by_cases hrj : r j = 0
    · rw [hrj]
      simp
      exact (hq j).le
    · have hrpos : 0 < r j := lt_of_le_of_ne (hr_nonneg j) (Ne.symm hrj)
      have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < q j / r j from div_pos (hq j) hrpos)
      have heq : Real.log (r j / q j) = -Real.log (q j / r j) := by
        rw [Real.log_div hrpos.ne' (hq j).ne', Real.log_div (hq j).ne' hrpos.ne']
        ring
      have hmul : r j * Real.log (q j / r j) ≤ q j - r j := by
        have h := mul_le_mul_of_nonneg_left hlog hrpos.le
        have hfield : r j * (q j / r j - 1) = q j - r j := by
          field_simp
        rwa [hfield] at h
      rw [heq]
      linarith
  have hdiff : (∑ i, p i * (∑ j, W i j * Real.log (W i j / q j)))
      - ∑ i, p i * (∑ j, W i j * Real.log (W i j / r j))
      = ∑ j, r j * Real.log (r j / q j) := by
    have hterm : ∀ i j, p i * (W i j * Real.log (W i j / q j))
        - p i * (W i j * Real.log (W i j / r j))
        = (p i * W i j) * Real.log (r j / q j) := by
      intro i j
      by_cases hrj : r j = 0
      · have hcontra : 0 < r j := by
          apply Finset.sum_pos
          · intro k _
            exact mul_pos (hp k) (hW k j)
          · exact ⟨i, Finset.mem_univ i⟩
        exact absurd hrj (ne_of_gt hcontra)
      · have hrpos : 0 < r j := lt_of_le_of_ne (hr_nonneg j) (Ne.symm hrj)
        have hlog : Real.log (W i j / q j) - Real.log (W i j / r j)
            = Real.log (r j / q j) := by
          rw [Real.log_div (hW i j).ne' (hq j).ne',
            Real.log_div (hW i j).ne' hrpos.ne',
            Real.log_div hrpos.ne' (hq j).ne']
          ring
        have h := congrArg (fun z => p i * W i j * z) hlog
        simp only [mul_sub] at h
        linarith [h]
    calc (∑ i, p i * (∑ j, W i j * Real.log (W i j / q j)))
          - ∑ i, p i * (∑ j, W i j * Real.log (W i j / r j))
        = ∑ i, ∑ j, ((p i * W i j) * Real.log (r j / q j)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have h := hterm i j
          linarith [h]
      _ = ∑ j, ∑ i, (p i * W i j) * Real.log (r j / q j) := Finset.sum_comm
      _ = ∑ j, r j * Real.log (r j / q j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_mul]
  have hge : (0:ℝ) ≤ ∑ j, r j * Real.log (r j / q j) := by
    have h : ∑ j, (r j - q j) ≤ ∑ j, r j * Real.log (r j / q j) :=
      Finset.sum_le_sum fun j _ => hgibbs j
    rw [Finset.sum_sub_distrib, hr_sum, hqsum] at h
    linarith
  linarith [hdiff, hge]
