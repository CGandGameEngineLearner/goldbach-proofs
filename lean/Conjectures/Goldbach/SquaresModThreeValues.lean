import Mathlib

theorem Conjectures.Goldbach.SquaresModThreeValues : (by
  classical
  exact ∀ x : ZMod 3, x ^ 2 = 0 ∨ x ^ 2 = 1) := by
  decide
