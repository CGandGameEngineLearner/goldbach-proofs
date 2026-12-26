import Mathlib

theorem Conjectures.MolsTen.BabaiNearestPlaneBound : ∀ (n : ℕ) (mu B r : Fin n → ℝ), (∀ i, |mu i| ≤ 1 / 2) → (∀ i, r i = mu i * B i) → (∀ i, (r i) ^ 2 ≤ (1 / 4) * (B i) ^ 2) ∧ ∑ i, (r i) ^ 2 ≤ (1 / 4) * ∑ i, (B i) ^ 2 := by
  intro n mu B r hmu hr
  have hpoint : ∀ i, (r i) ^ 2 ≤ (1 / 4) * (B i) ^ 2 := by
    intro i
    have habs := abs_le.mp (hmu i)
    have hmu2 : (mu i) ^ 2 ≤ 1 / 4 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 - mu i by linarith)
        (show (0 : ℝ) ≤ 1 / 2 + mu i by linarith)]
    rw [hr i]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmu2) (sq_nonneg (B i))]
  refine ⟨hpoint, ?_⟩
  calc ∑ i, (r i) ^ 2 ≤ ∑ i, (1 / 4) * (B i) ^ 2 :=
        Finset.sum_le_sum fun i _ => hpoint i
    _ = (1 / 4) * ∑ i, (B i) ^ 2 := by rw [← Finset.mul_sum]
