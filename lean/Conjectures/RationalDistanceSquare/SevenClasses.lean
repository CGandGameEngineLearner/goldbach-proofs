import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Even

private instance sqDecSeven (x : ZMod 7) : Decidable (IsSquare x) :=
  inferInstanceAs (Decidable (∃ z : ZMod 7, x = z * z))

theorem Conjectures.RationalDistanceSquare.SevenClasses : (by
  classical
  exact ∀ x y : ZMod 7,
    (IsSquare (x ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + y ^ 2) ∧
      IsSquare ((x - 1) ^ 2 + (y - 1) ^ 2) ∧
      IsSquare (x ^ 2 + (y - 1) ^ 2)) ↔
    ((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)) ∨ (x = 4 ∧ y = 4)) := by
  decide +kernel
