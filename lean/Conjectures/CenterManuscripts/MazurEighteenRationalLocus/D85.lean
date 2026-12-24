import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D76
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D84
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D48

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenFinalRankZero.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenFinalRankZero

noncomputable section

open MazurTorsion.XOneEighteenQuotientTwoDescentModel
open MazurTorsion.XOneEighteenQuotientRankZero
open MazurTorsion.XOneEighteenQuotientReductionAtSeventeen
open MazurTorsion.XOneEighteenRealCubicQuotient
open MazurTorsion.XOneEighteenMinimalTwoDescentModel

abbrev minimalDoublingRange :
    AddSubgroup minimalDescentCurve.toAffine.Point :=
  (nsmulAddMonoidHom
    (α := minimalDescentCurve.toAffine.Point) 2).range

theorem minimalDoublingRange_eq_top_of_range_mu_eq_bot
    (hmu :
      (WeierstrassCurve.Affine.μ
        (W := minimalDescentCurve.toAffine)).range = ⊥) :
    minimalDoublingRange = ⊤ := by
  apply top_unique
  intro P _
  have hmemRange :
      WeierstrassCurve.Affine.μ
          (W := minimalDescentCurve.toAffine) (.ofAdd P) ∈
        (WeierstrassCurve.Affine.μ
          (W := minimalDescentCurve.toAffine)).range :=
    ⟨.ofAdd P, rfl⟩
  rw [hmu] at hmemRange
  have hmemKer :
      .ofAdd P ∈
        (WeierstrassCurve.Affine.μ
          (W := minimalDescentCurve.toAffine)).ker := by
    simpa only [MonoidHom.mem_ker, Subgroup.mem_bot] using hmemRange
  rw [WeierstrassCurve.Affine.ker_μ_eq] at hmemKer
  change P ∈
    (nsmulAddMonoidHom
      (α := minimalDescentCurve.toAffine.Point) 2).range
  simpa only [Multiplicative.mem_toSubgroup, toAdd_ofAdd] using hmemKer

theorem minimal_point_fg_of_range_mu_eq_bot
    (hmu :
      (WeierstrassCurve.Affine.μ
        (W := minimalDescentCurve.toAffine)).range = ⊥) :
    AddGroup.FG minimalDescentCurve.toAffine.Point := by
  apply WeierstrassCurve.Affine.fg_point_of_finiteIndex_two
    minimalDescentCurve
  change minimalDoublingRange.FiniteIndex
  rw [minimalDoublingRange_eq_top_of_range_mu_eq_bot hmu]
  infer_instance

theorem minimal_point_rank_zero_of_range_mu_eq_bot
    (hmu :
      (WeierstrassCurve.Affine.μ
        (W := minimalDescentCurve.toAffine)).range = ⊥) :
    Module.finrank ℤ minimalDescentCurve.toAffine.Point = 0 := by
  letI : AddGroup.FG minimalDescentCurve.toAffine.Point :=
    minimal_point_fg_of_range_mu_eq_bot hmu
  have hformula :=
    AddSubgroup.index_range_nsmul_of_fg
      minimalDescentCurve.toAffine.Point (by norm_num : (2 : ℕ) ≠ 0)
  have hrange :
      (nsmulAddMonoidHom
        (α := minimalDescentCurve.toAffine.Point) 2).range = ⊤ :=
    minimalDoublingRange_eq_top_of_range_mu_eq_bot hmu
  rw [hrange] at hformula
  have hformula' :
      1 = 2 ^ Module.finrank ℤ minimalDescentCurve.toAffine.Point *
        Nat.card
          (nsmulAddMonoidHom
            (α := minimalDescentCurve.toAffine.Point) 2).ker := by
    simpa only [AddSubgroup.index_top] using hformula
  have hpow :
      2 ^ Module.finrank ℤ minimalDescentCurve.toAffine.Point = 1 :=
    Nat.dvd_one.mp ⟨_, hformula'⟩
  simpa using hpow

theorem minimal_point_finite_of_range_mu_eq_bot
    (hmu :
      (WeierstrassCurve.Affine.μ
        (W := minimalDescentCurve.toAffine)).range = ⊥) :
    Finite minimalDescentCurve.toAffine.Point := by
  letI : AddGroup.FG minimalDescentCurve.toAffine.Point :=
    minimal_point_fg_of_range_mu_eq_bot hmu
  letI : Module.Finite ℤ minimalDescentCurve.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr
      (minimal_point_fg_of_range_mu_eq_bot hmu)
  have hmoduleTorsion :
      Module.IsTorsion ℤ minimalDescentCurve.toAffine.Point :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp
      (minimal_point_rank_zero_of_range_mu_eq_bot hmu)
  exact AddCommGroup.finite_of_fg_torsion
    minimalDescentCurve.toAffine.Point
      (AddMonoid.isTorsion_iff_isTorsion_int.mpr hmoduleTorsion)

theorem quotient_point_finite_of_minimal_range_mu_eq_bot
    (hmu :
      (WeierstrassCurve.Affine.μ
        (W := minimalDescentCurve.toAffine)).range = ⊥) :
    Finite quotientCurve.toAffine.Point := by
  letI : Finite minimalDescentCurve.toAffine.Point :=
    minimal_point_finite_of_range_mu_eq_bot hmu
  exact Finite.of_equiv minimalDescentCurve.toAffine.Point
    quotientToMinimalDescentEquiv.symm.toEquiv

theorem no_noncuspidal_point_of_minimal_range_mu_eq_bot
    (hmu :
      (WeierstrassCurve.Affine.μ
        (W := minimalDescentCurve.toAffine)).range = ⊥)
    (x y : ℚ) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hcurve :
      y ^ 2 =
        MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial x) :
    False := by
  letI : Finite quotientCurve.toAffine.Point :=
    quotient_point_finite_of_minimal_range_mu_eq_bot hmu
  exact no_noncuspidal_point_of_finite_quotient x y hx0 hx1 hcurve

theorem rationalPoint_addOrderOf_ne_eighteen_of_minimal_range_mu_eq_bot
    (hmu :
      (WeierstrassCurve.Affine.μ
        (W := minimalDescentCurve.toAffine)).range = ⊥)
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : E.toAffine.Point) :
    addOrderOf Q ≠ 18 := by
  apply
    MazurTorsion.Kubert.rationalPoint_addOrderOf_ne_eighteen_of_noNoncuspidalPoint
      E Q
  intro x y hx0 hx1 hcurve
  exact no_noncuspidal_point_of_minimal_range_mu_eq_bot
    hmu x y hx0 hx1 hcurve

theorem no_noncuspidal_point_of_range_mu_eq_bot
    (hmu :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥)
    (x y : ℚ) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hcurve :
      y ^ 2 =
        MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial x) :
    False := by
  letI : Finite quotientCurve.toAffine.Point :=
    quotient_point_finite_of_range_mu_eq_bot hmu
  exact no_noncuspidal_point_of_finite_quotient x y hx0 hx1 hcurve

theorem rationalPoint_addOrderOf_ne_eighteen_of_range_mu_eq_bot
    (hmu :
      (WeierstrassCurve.Affine.μ
        (W := descentCurve.toAffine)).range = ⊥)
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : E.toAffine.Point) :
    addOrderOf Q ≠ 18 := by
  apply
    MazurTorsion.Kubert.rationalPoint_addOrderOf_ne_eighteen_of_noNoncuspidalPoint
      E Q
  intro x y hx0 hx1 hcurve
  exact no_noncuspidal_point_of_range_mu_eq_bot
    hmu x y hx0 hx1 hcurve

end

end MazurTorsion.XOneEighteenFinalRankZero
