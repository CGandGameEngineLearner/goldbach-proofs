import Mathlib

/-!
Small cut: on `(10^8, 5 * 10^8]` the real number `x1` is nonnegative, since the
lower bound `10^8 < x1` already gives `0 ≤ x1`.
-/

theorem Conjectures.Cuts.Task9d891a99639cd5e4daf0ab0e :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) < x1 → x1 ≤ (5 : ℝ) * (10 : ℝ) ^ (8 : ℕ) → (0 : ℝ) ≤ x1 := by
  intro x1 h1 _h2
  have hpos : (0 : ℝ) ≤ (10 : ℝ) ^ (8 : ℕ) := by positivity
  linarith
