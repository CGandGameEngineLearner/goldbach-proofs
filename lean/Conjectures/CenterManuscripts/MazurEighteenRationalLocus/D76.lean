import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D33
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D65
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D43

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenQuotientRankZero.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenQuotientRankZero

noncomputable section

open MazurTorsion.XOneEighteenQuotientTwoDescentModel
open MazurTorsion.XOneEighteenRealCubicQuotient

abbrev descentDoublingRange :
    AddSubgroup descentCurve.toAffine.Point :=
  (nsmulAddMonoidHom (α := descentCurve.toAffine.Point) 2).range

theorem descentDoublingRange_eq_top_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    descentDoublingRange = ⊤ := by
  apply top_unique
  intro P _
  have hmemRange :
      WeierstrassCurve.Affine.μ
          (W := descentCurve.toAffine) (.ofAdd P) ∈
        (WeierstrassCurve.Affine.μ
          (W := descentCurve.toAffine)).range :=
    ⟨.ofAdd P, rfl⟩
  rw [hμ] at hmemRange
  have hmemKer :
      .ofAdd P ∈
        (WeierstrassCurve.Affine.μ
          (W := descentCurve.toAffine)).ker := by
    simpa only [MonoidHom.mem_ker, Subgroup.mem_bot] using hmemRange
  rw [WeierstrassCurve.Affine.ker_μ_eq] at hmemKer
  change P ∈
    (nsmulAddMonoidHom
      (α := descentCurve.toAffine.Point) 2).range
  simpa only [Multiplicative.mem_toSubgroup, toAdd_ofAdd] using hmemKer

theorem descent_doubling_finiteIndex_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    descentDoublingRange.FiniteIndex := by
  rw [descentDoublingRange_eq_top_of_range_mu_eq_bot hμ]
  infer_instance

theorem descent_point_fg_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    AddGroup.FG descentCurve.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_finiteIndex_two descentCurve
    (descent_doubling_finiteIndex_of_range_mu_eq_bot hμ)

theorem descent_point_rank_zero_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    Module.finrank ℤ descentCurve.toAffine.Point = 0 := by
  letI : AddGroup.FG descentCurve.toAffine.Point :=
    descent_point_fg_of_range_mu_eq_bot hμ
  have hformula :=
    AddSubgroup.index_range_nsmul_of_fg
      descentCurve.toAffine.Point (by norm_num : (2 : ℕ) ≠ 0)
  have hrange :
      (nsmulAddMonoidHom
        (α := descentCurve.toAffine.Point) 2).range = ⊤ :=
    descentDoublingRange_eq_top_of_range_mu_eq_bot hμ
  rw [hrange] at hformula
  have hformula' :
      1 = 2 ^ Module.finrank ℤ descentCurve.toAffine.Point *
        Nat.card
          (nsmulAddMonoidHom
            (α := descentCurve.toAffine.Point) 2).ker := by
    simpa only [AddSubgroup.index_top] using hformula
  have hpow : 2 ^ Module.finrank ℤ descentCurve.toAffine.Point = 1 :=
    Nat.dvd_one.mp ⟨_, hformula'⟩
  simpa using hpow

theorem descent_point_finite_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    Finite descentCurve.toAffine.Point := by
  letI : AddGroup.FG descentCurve.toAffine.Point :=
    descent_point_fg_of_range_mu_eq_bot hμ
  letI : Module.Finite ℤ descentCurve.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr
      (descent_point_fg_of_range_mu_eq_bot hμ)
  have hmoduleTorsion :
      Module.IsTorsion ℤ descentCurve.toAffine.Point :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp
      (descent_point_rank_zero_of_range_mu_eq_bot hμ)
  exact AddCommGroup.finite_of_fg_torsion descentCurve.toAffine.Point
    (AddMonoid.isTorsion_iff_isTorsion_int.mpr hmoduleTorsion)

theorem quotient_point_finite_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    Finite quotientCurve.toAffine.Point := by
  letI : Finite descentCurve.toAffine.Point :=
    descent_point_finite_of_range_mu_eq_bot hμ
  exact Finite.of_equiv descentCurve.toAffine.Point
    quotientToDescentEquiv.symm.toEquiv

theorem quotient_point_fg_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    AddGroup.FG quotientCurve.toAffine.Point := by
  letI : Finite quotientCurve.toAffine.Point :=
    quotient_point_finite_of_range_mu_eq_bot hμ
  infer_instance

theorem quotient_point_rank_zero_of_range_mu_eq_bot
    (hμ :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥) :
    Module.finrank ℤ quotientCurve.toAffine.Point = 0 := by
  calc
    Module.finrank ℤ quotientCurve.toAffine.Point =
        Module.finrank ℤ descentCurve.toAffine.Point :=
      quotientToDescentEquiv.toIntLinearEquiv.finrank_eq
    _ = 0 := descent_point_rank_zero_of_range_mu_eq_bot hμ

end

end MazurTorsion.XOneEighteenQuotientRankZero
