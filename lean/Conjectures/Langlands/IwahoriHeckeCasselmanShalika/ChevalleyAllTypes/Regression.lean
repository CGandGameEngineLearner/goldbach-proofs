import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.G2Chevalley
import Mathlib.Data.ZMod.Basic

namespace LanglandsGroups.ChevalleyAllTypes.G2
open PosRoot

theorem char_two (t u : ZMod 2) :
    Table.comm (X a t) (X c u) = X e (t^2*u) * X f (t*u^2) := by
  rw [short_short,show (-2 : ZMod 2) = 0 by decide,show (-3 : ZMod 2) = 1 by decide]
  simp [root_zero]

theorem char_three (t u : ZMod 3) :
    Table.comm (X a t) (X c u) = X d (t*u) ∧
    Table.comm (X a t) (X d u) = 1 ∧ Table.comm (X c t) (X d u) = 1 := by
  rw [short_short,pair_ad,pair_cd,show (-2 : ZMod 3) = 1 by decide,
    show (-3 : ZMod 3) = 0 by decide,show (3 : ZMod 3) = 0 by decide]
  simp [root_zero]

theorem char_five (t u : ZMod 5) :
    Table.comm (X a t) (X c u) = X d (3*t*u) * X e (2*t^2*u) * X f (2*t*u^2) := by
  rw [short_short,show (-2 : ZMod 5) = 3 by decide,show (-3 : ZMod 5) = 2 by decide]

/-- The d-coordinate is visible on the fifth basis vector, the e-coordinate
on the seventh. These witnesses distinguish the simple commutator even in
characteristics 2 and 3. -/
theorem simple_coordinates {R : Type*} [CommRing R] (t u : R) :
    (Table.comm (X a t) (X b u) (0,0,0,0,1,0,0)).2.1 = t^2*u ∧
    (Table.comm (X a t) (X b u) (0,0,0,0,0,0,1)).2.2.1 = -(t^3*u) := by
  rw [simple]
  simp [X, Equiv.Perm.mul_apply, act]

theorem simple_bad_coeffs :
    (Table.comm (X a (1 : ZMod 2)) (X b 1) (0,0,0,0,1,0,0)).2.1 ≠ 2 ∧
    (Table.comm (X a (1 : ZMod 3)) (X b 1) (0,0,0,0,0,0,1)).2.2.1 ≠ -3 ∧
    (Table.comm (X a (1 : ZMod 5)) (X b 1) (0,0,0,0,1,0,0)).2.1 = 1 := by
  rw [(simple_coordinates _ _).1,(simple_coordinates _ _).2,(simple_coordinates _ _).1]
  decide

end LanglandsGroups.ChevalleyAllTypes.G2
