import Mathlib

theorem Conjectures.Goldbach.SquaresModFourPair : (by
  classical
  exact ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1) := by
  decide
