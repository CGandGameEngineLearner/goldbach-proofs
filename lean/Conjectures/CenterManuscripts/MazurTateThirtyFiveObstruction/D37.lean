import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D29

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveQuotient.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.OrderThirtyFive

def optimalQuotientModel : WeierstrassCurve ℚ :=
  ⟨0, 1, 1, 9, 1⟩

def optimalQuotientModelIntegral : WeierstrassCurve ℤ :=
  ⟨0, 1, 1, 9, 1⟩

theorem optimalQuotientModelIntegral_discriminant :
    optimalQuotientModelIntegral.Δ = -42875 := by
  norm_num [optimalQuotientModelIntegral, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem map_optimalQuotientModelIntegral :
    (optimalQuotientModelIntegral.map (algebraMap ℤ ℚ)).toAffine =
      optimalQuotientModel.toAffine := by
  ext <;> simp [optimalQuotientModelIntegral, optimalQuotientModel]

instance optimalQuotientModel_isElliptic : optimalQuotientModel.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [optimalQuotientModel, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

def threeTorsionCurve : WeierstrassCurve ℚ :=
  ⟨4, 0, 7, 0, 0⟩

instance threeTorsionCurve_isElliptic : threeTorsionCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [threeTorsionCurve, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

def threeTorsionChange : WeierstrassCurve.VariableChange ℚ :=
  WeierstrassCurve.VariableChange.mk 1 1 2 3

theorem threeTorsionChange_smul :
    threeTorsionChange • optimalQuotientModel = threeTorsionCurve := by
  ext <;>
    norm_num [WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆,
      threeTorsionChange, optimalQuotientModel, threeTorsionCurve]

noncomputable def threeTorsionEquiv :
    threeTorsionCurve.toAffine.Point ≃+
      optimalQuotientModel.toAffine.Point :=
  (WeierstrassCurve.Affine.Point.equivOfEq
      threeTorsionChange_smul.symm).trans
    (WeierstrassCurve.Affine.Point.equivVariableChange
      optimalQuotientModel threeTorsionChange)

private theorem threeTorsionOrigin_nonsingular :
    threeTorsionCurve.toAffine.Nonsingular 0 0 := by
  apply threeTorsionCurve.toAffine.equation_iff_nonsingular.mp
  norm_num [WeierstrassCurve.Affine.equation_iff,
    threeTorsionCurve]

def threeTorsionOrigin : threeTorsionCurve.toAffine.Point :=
  .some 0 0 threeTorsionOrigin_nonsingular

private theorem double_threeTorsionOrigin :
    (2 : ℕ) • threeTorsionOrigin = -threeTorsionOrigin := by
  simp only [two_nsmul, threeTorsionOrigin]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne]
  · rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · norm_num [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope,
        WeierstrassCurve.Affine.negY, threeTorsionCurve]
    · norm_num [WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope,
        WeierstrassCurve.Affine.negY, threeTorsionCurve]
  · norm_num [WeierstrassCurve.Affine.negY, threeTorsionCurve]

private theorem three_nsmul_threeTorsionOrigin :
    (3 : ℕ) • threeTorsionOrigin = 0 := by
  calc
    (3 : ℕ) • threeTorsionOrigin =
        threeTorsionOrigin + (2 : ℕ) • threeTorsionOrigin := by abel
    _ = threeTorsionOrigin + -threeTorsionOrigin := by
      rw [double_threeTorsionOrigin]
    _ = 0 := add_neg_cancel _

theorem addOrderOf_threeTorsionOrigin :
    addOrderOf threeTorsionOrigin = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply addOrderOf_eq_prime three_nsmul_threeTorsionOrigin
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

def modelThreeTorsion : optimalQuotientModel.toAffine.Point :=
  .some 1 3 (by
    apply optimalQuotientModel.toAffine.equation_iff_nonsingular.mp
    norm_num [WeierstrassCurve.Affine.equation_iff,
      optimalQuotientModel])

theorem threeTorsionEquiv_origin :
    threeTorsionEquiv threeTorsionOrigin = modelThreeTorsion := by
  rw [threeTorsionEquiv]
  simp only [AddEquiv.trans_apply]
  rw [threeTorsionOrigin]
  rw [WeierstrassCurve.Affine.Point.equivOfEq_some]
  rw [WeierstrassCurve.Affine.Point.equivVariableChange_some]
  apply WeierstrassCurve.Affine.Point.some_eq_some optimalQuotientModel
  · norm_num [threeTorsionChange]
  · norm_num [threeTorsionChange]

theorem addOrderOf_modelThreeTorsion :
    addOrderOf modelThreeTorsion = 3 := by
  rw [← threeTorsionEquiv_origin,
    AddEquiv.addOrderOf_eq threeTorsionEquiv]
  exact addOrderOf_threeTorsionOrigin

end MazurTorsion.OrderThirtyFive
