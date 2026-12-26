import Mathlib

theorem Conjectures.MolsTen.LogisticHessianPsdBound : ∀ (n : ℕ) (p a : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) → 0 ≤ ∑ i, p i * (1 - p i) * (a i) ^ 2 ∧ ∑ i, p i * (1 - p i) * (a i) ^ 2 ≤ (1 / 4) * ∑ i, (a i) ^ 2 := by
  intro n p a hp0 hp1
  constructor
  · exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hp0 i) (sub_nonneg.mpr (hp1 i))) (sq_nonneg _)
  · calc ∑ i, p i * (1 - p i) * (a i) ^ 2
        ≤ ∑ i, (1 / 4) * (a i) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hple : p i * (1 - p i) ≤ 1 / 4 := by
            nlinarith [sq_nonneg (p i - 1 / 2)]
          exact mul_le_mul_of_nonneg_right hple (sq_nonneg _)
      _ = (1 / 4) * ∑ i, (a i) ^ 2 := by rw [← Finset.mul_sum]
