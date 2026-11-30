import Mathlib
import Conjectures.Cuts.Task76de8de11197dc63a08c7867

/-- Lower-side θ bound on `1e9 < x`, one line from `Task76de8de1`. -/
theorem Conjectures.Cuts.Task1d1dfda69fdec4593db2cca1 :
    ∀ x1 > (2 : ℝ), (3000 : ℝ) ≤ Real.log x1 → (10 : ℝ) ^ (9 : ℕ) < x1 →
      x1 - Chebyshev.theta x1 ≤ 9e-7 * x1 / Real.log x1 := by
  intro x hx hlog _
  have h := Conjectures.Cuts.Task76de8de11197dc63a08c7867 x hx hlog
  linarith
