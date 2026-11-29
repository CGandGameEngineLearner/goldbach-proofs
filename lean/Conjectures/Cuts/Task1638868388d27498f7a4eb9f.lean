import Mathlib

theorem Conjectures.Cuts.Task1638868388d27498f7a4eb9f : (∀ (x1 : ℝ) (x2 : ℕ), (0 : ℝ) < x1 → x1 / (2 : ℝ) * ↑x2 / (2 : ℝ) ≤ x1 * ↑x2 / (2 : ℝ)) := by
  intro x1 x2 hx1
  have h : (0 : ℝ) ≤ x1 * (x2 : ℝ) := mul_nonneg hx1.le (Nat.cast_nonneg x2)
  rw [show x1 / (2 : ℝ) * ↑x2 / (2 : ℝ) = (x1 * ↑x2) / 4 by ring,
    show x1 * ↑x2 / (2 : ℝ) = (x1 * ↑x2) / 2 by ring]
  linarith [h]
