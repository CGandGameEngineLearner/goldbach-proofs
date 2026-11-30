import Mathlib
import Conjectures.Cuts.Task75a92d36732d0daee7a8d532

/-- Upper-side θ bound on `1e9 < x` with `log x >= 3000`, one line from `Task75a92d36`. -/
theorem Conjectures.Cuts.Task4fbdd7306b23cdc4380840d1 :
    ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → (10 : ℝ) ^ (9 : ℕ) < x1 →
      Chebyshev.theta x1 - x1 ≤ 9e-7 * x1 / Real.log x1 := by
  intro x hx hlog _
  exact Conjectures.Cuts.Task75a92d36732d0daee7a8d532 x hx hlog
