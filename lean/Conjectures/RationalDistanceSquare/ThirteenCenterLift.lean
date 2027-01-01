import Mathlib

theorem Conjectures.RationalDistanceSquare.ThirteenCenterLift : (by
  classical
  exact ∀ x y : ZMod 169, x.val % 13 = 7 → (y.val % 13 = 5 ∨ y.val % 13 = 9) →
    IsSquare (x ^ 2 + (y - 1) ^ 2) → IsSquare ((x - 1) ^ 2 + (y - 1) ^ 2) →
    IsSquare (x ^ 2 + y ^ 2) → IsSquare ((x - 1) ^ 2 + y ^ 2) →
    x = 85 ∧ (y = 35 ∨ y = 135)) := by
  decide +kernel
