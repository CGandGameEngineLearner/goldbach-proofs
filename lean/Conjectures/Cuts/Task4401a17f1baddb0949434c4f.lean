import Mathlib
import Conjectures.Cuts.Task75a92d36732d0daee7a8d532

/-- Conditional upper bound: only the positive side is claimed, one line from `Task75a92d36`. -/
theorem Conjectures.Cuts.Task4401a17f1baddb0949434c4f :
    ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 →
      (0 : ℝ) < Chebyshev.theta x1 - x1 →
      Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1 := by
  intro x hx hlog _
  exact Conjectures.Cuts.Task75a92d36732d0daee7a8d532 x hx hlog
