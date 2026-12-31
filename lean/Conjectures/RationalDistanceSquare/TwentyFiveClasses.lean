import Mathlib.Data.ZMod.Basic

theorem Conjectures.RationalDistanceSquare.TwentyFiveClasses : (by
  classical
  exact ∀ x y : ZMod 25,
    (IsSquare (x ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + (y - 1) ^ 2) ∧
      IsSquare (x ^ 2 + (y - 1) ^ 2)) ↔
    ((x = 10 ∨ x = 16) ∧ y = 13) ∨ ((y = 10 ∨ y = 16) ∧ x = 13)) := by
  simp only [IsSquare]
  set_option maxHeartbeats 3000000 in
    decide +kernel
