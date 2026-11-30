import Mathlib
import Conjectures.Cuts.Taskecd192f971c51a98131e4bec

theorem Conjectures.Cuts.Task09cef3d71e75e20fbbb206ce :
    ∀ (x1 : ℝ), (2 : ℝ) < x1 → (3000 : ℝ) ≤ Real.log x1 → -(875e-9 * x1 / Real.log x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x h2 hlog
  exact (abs_le.mp (Conjectures.Cuts.Taskecd192f971c51a98131e4bec x h2 hlog)).1
