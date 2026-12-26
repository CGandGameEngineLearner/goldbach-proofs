import Mathlib

theorem Conjectures.MolsTen.GibbsInequality : ∀ (n : ℕ) (p q : Fin n → ℝ), (∀ i, 0 < p i) → (∀ i, 0 < q i) → ∑ i, p i = 1 → ∑ i, q i = 1 → 0 ≤ ∑ i, p i * Real.log (p i / q i) := by
  intro n p q hp hq hpsum hqsum
  have hpoint : ∀ i, p i * Real.log (q i / p i) ≤ q i - p i := by
    intro i
    have hlog : Real.log (q i / p i) ≤ q i / p i - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have h := mul_le_mul_of_nonneg_left hlog (hp i).le
    have heq : p i * (q i / p i - 1) = q i - p i := by rw [mul_sub, mul_div_cancel₀ _ (hp i).ne', mul_one]
    rwa [heq] at h
  have hsum : ∑ i, p i * Real.log (q i / p i) ≤ 0 := by
    calc ∑ i, p i * Real.log (q i / p i) ≤ ∑ i, (q i - p i) :=
          Finset.sum_le_sum fun i _ => hpoint i
      _ = 0 := by rw [Finset.sum_sub_distrib, hpsum, hqsum]; norm_num
  have heq : ∑ i, p i * Real.log (p i / q i)
      = -∑ i, p i * Real.log (q i / p i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_div (hp i).ne' (hq i).ne', Real.log_div (hq i).ne' (hp i).ne']
    ring
  rw [heq]
  linarith
