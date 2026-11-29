import Mathlib

theorem Conjectures.Goldbach.ExceptionLtwoSplit :
    ∀ (I : Finset ℕ) (e h : ℕ → ℝ),
      Finset.sum I (fun n => (e n + h n) ^ 2)
        ≤ 2 * (Finset.sum I (fun n => (e n) ^ 2) + Finset.sum I (fun n => (h n) ^ 2)) := by
  intro I e h
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  nlinarith [sq_nonneg (e n - h n)]
