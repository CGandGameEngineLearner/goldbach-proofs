import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U04

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.FieldMordellWeil.
-/
/- The proof of finite generation below uses Michael Stoll’s Mordell-Weil theorem.
   Source and modification notices are in the seven accompanying modules.
   Apache-2.0, https://github.com/MichaelStollBayreuth/EllipticCurves/tree/2164fb57f067b75cd515029cddb2be50fd059983 -/

theorem Conjectures.CenterManuscripts.FieldMordellWeil : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic], Module.Finite ℤ E.toAffine.Point) := by
  classical
  intro K _ _ E _
  exact Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField (W := E.toAffine))
