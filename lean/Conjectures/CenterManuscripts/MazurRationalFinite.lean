import Mathlib
import Conjectures.CenterManuscripts.MazurFiniteGeneration
import Conjectures.CenterManuscripts.FieldMordellWeil

theorem Conjectures.CenterManuscripts.MazurRationalFinite : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], let G := E.toAffine.Point; let T := {P : G | ∃ n : ℕ, 0 < n ∧ n • P = 0}; T.Finite) := by
  intro E _
  exact Conjectures.CenterManuscripts.MazurFiniteGeneration E
    (Module.Finite.iff_addGroup_fg.mpr
      (WeierstrassCurve.Affine.fg_point_of_numberField (W := E.toAffine)))
