import Mathlib

theorem Conjectures.Cuts.Task8cb17a378abae4ec662b9055 :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (2 : ℝ) * (10 : ℝ) ^ (9 : ℕ) →
      Chebyshev.psi x1 - x1 ≤ (0 : ℝ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x1 _ _ h
  have hs : (0 : ℝ) ≤ √x1 := Real.sqrt_nonneg x1
  have hmul : (0 : ℝ) ≤ 0.94 * √x1 := mul_nonneg (by norm_num) hs
  linarith
