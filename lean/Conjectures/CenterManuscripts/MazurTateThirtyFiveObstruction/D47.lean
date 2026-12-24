import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D46

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI Codex
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveQuotientMap.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open scoped WeierstrassCurve.Affine

namespace MazurTorsion.OrderThirtyFive

def xZeroThirtyFivePolynomial (x : ℚ) : ℚ :=
  x ^ 8 - 4 * x ^ 7 - 6 * x ^ 6 - 4 * x ^ 5 - 9 * x ^ 4 +
    4 * x ^ 3 - 6 * x ^ 2 + 4 * x + 1

def IsXZeroThirtyFiveAffinePoint (x y : ℚ) : Prop :=
  y ^ 2 = xZeroThirtyFivePolynomial x

def wFiveX (x : ℚ) : ℚ :=
  -1 / x

def wFiveY (x y : ℚ) : ℚ :=
  y / x ^ 4

def quotientU (x : ℚ) : ℚ :=
  x - 1 / x

def quotientV (x y : ℚ) : ℚ :=
  y * (1 + 1 / x ^ 4)

def quotientW (x : ℚ) : ℚ :=
  (quotientU x - 6) / (quotientU x + 1)

def quotientZ (x y : ℚ) : ℚ :=
  7 * quotientV x y /
      (2 * (quotientU x ^ 2 + 2) * (quotientU x + 1) ^ 2) - 1 / 2

theorem wFiveX_wFiveX {x : ℚ} (_hx : x ≠ 0) :
    wFiveX (wFiveX x) = x := by
  simp [wFiveX]

theorem wFive_preserves_affineEquation {x y : ℚ}
    (hx : x ≠ 0) (hxy : IsXZeroThirtyFiveAffinePoint x y) :
    IsXZeroThirtyFiveAffinePoint (wFiveX x) (wFiveY x y) := by
  dsimp only [IsXZeroThirtyFiveAffinePoint, wFiveX, wFiveY,
    xZeroThirtyFivePolynomial] at hxy ⊢
  field_simp [hx] at hxy ⊢
  nlinarith

theorem quotientU_wFive {x : ℚ} (_hx : x ≠ 0) :
    quotientU (wFiveX x) = quotientU x := by
  simp [quotientU, wFiveX]
  ring

theorem quotientV_wFive {x y : ℚ} (hx : x ≠ 0) :
    quotientV (wFiveX x) (wFiveY x y) = quotientV x y := by
  simp [quotientV, wFiveX, wFiveY]
  field_simp [hx]
  ring

theorem quotientU_add_one_ne_zero (x : ℚ) :
    quotientU x + 1 ≠ 0 := by
  by_cases hx : x = 0
  · subst x
    norm_num [quotientU]
  intro hu
  have hquad : x ^ 2 + x - 1 = 0 := by
    have hu' := congrArg (fun q : ℚ ↦ q * x) hu
    dsimp only [quotientU] at hu'
    field_simp [hx] at hu'
    nlinarith
  have hfive : ¬ IsSquare (5 : ℚ) := by norm_num
  apply hfive
  refine ⟨2 * x + 1, ?_⟩
  nlinarith

theorem quotientU_sq_add_two_ne_zero (x : ℚ) :
    quotientU x ^ 2 + 2 ≠ 0 := by
  nlinarith [sq_nonneg (quotientU x)]

theorem quotient_invariants_equation {x y : ℚ}
    (hx : x ≠ 0) (hxy : IsXZeroThirtyFiveAffinePoint x y) :
    quotientV x y ^ 2 =
      (quotientU x + 1) * (quotientU x ^ 2 + 2) ^ 2 *
        (quotientU x ^ 3 - 5 * quotientU x ^ 2 +
          3 * quotientU x - 19) := by
  dsimp only [IsXZeroThirtyFiveAffinePoint, xZeroThirtyFivePolynomial,
    quotientU, quotientV] at hxy ⊢
  field_simp [hx] at hxy ⊢
  nlinarith

theorem quotient_coordinates_equation {x y : ℚ}
    (hx : x ≠ 0) (hxy : IsXZeroThirtyFiveAffinePoint x y) :
    quotientZ x y ^ 2 + quotientZ x y =
      quotientW x ^ 3 + quotientW x ^ 2 + 9 * quotientW x + 1 := by
  have hinv := quotient_invariants_equation hx hxy
  have hu := quotientU_add_one_ne_zero x
  have hu2 := quotientU_sq_add_two_ne_zero x
  dsimp only [quotientW, quotientZ]
  field_simp [hu, hu2]
  linear_combination 49 * hinv

noncomputable def quotientPoint (x y : ℚ) (hx : x ≠ 0)
    (hxy : IsXZeroThirtyFiveAffinePoint x y) :
    optimalQuotientModel.toAffine.Point :=
  .some (quotientW x) (quotientZ x y) (by
    apply optimalQuotientModel.toAffine.equation_iff_nonsingular.mp
    simpa [WeierstrassCurve.Affine.equation_iff,
      optimalQuotientModel] using quotient_coordinates_equation hx hxy)

theorem optimalQuotientModel_point_eq_zero_or_visible
    (P : optimalQuotientModel.toAffine.Point) :
    P = 0 ∨ P = modelThreeTorsion ∨ P = -modelThreeTorsion := by
  letI : Finite optimalQuotientModel.toAffine.Point :=
    optimalQuotientModel_finite
  obtain ⟨n, hn⟩ := torsion_point_eq_zsmul_modelThreeTorsion P
    (isOfFinAddOrder_of_finite P)
  have hnonneg : 0 ≤ n % 3 := Int.emod_nonneg n (by norm_num)
  have hlt : n % 3 < 3 := Int.emod_lt_of_pos n (by norm_num)
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hreduce : (n % 3) • modelThreeTorsion = n • modelThreeTorsion := by
    simpa [addOrderOf_modelThreeTorsion] using
      mod_addOrderOf_zsmul modelThreeTorsion n
  have hthree : (3 : ℤ) • modelThreeTorsion = 0 := by
    change (3 : ℕ) • modelThreeTorsion = 0
    rw [← addOrderOf_modelThreeTorsion]
    exact addOrderOf_nsmul_eq_zero modelThreeTorsion
  have htwo : (2 : ℤ) • modelThreeTorsion = -modelThreeTorsion := by
    calc
      (2 : ℤ) • modelThreeTorsion =
          (3 : ℤ) • modelThreeTorsion - modelThreeTorsion := by abel
      _ = -modelThreeTorsion := by rw [hthree]; simp
  rcases hcases with hzero | hone | htwo'
  · left
    rw [hn, ← hreduce, hzero, zero_zsmul]
  · right; left
    rw [hn, ← hreduce, hone, one_zsmul]
  · right; right
    rw [hn, ← hreduce, htwo', htwo]

theorem quotientW_eq_one_of_affinePoint {x y : ℚ}
    (hx : x ≠ 0) (hxy : IsXZeroThirtyFiveAffinePoint x y) :
    quotientW x = 1 := by
  let P := quotientPoint x y hx hxy
  rcases optimalQuotientModel_point_eq_zero_or_visible P with hzero | hvisible | hvisible
  · exact (WeierstrassCurve.Affine.Point.some_ne_zero _ hzero).elim
  · have hcoords : quotientW x = 1 ∧ quotientZ x y = 3 := by
      simpa only [P, quotientPoint, modelThreeTorsion,
        WeierstrassCurve.Affine.Point.some.injEq] using hvisible
    exact hcoords.1
  · have hcoords : quotientW x = 1 ∧
        quotientZ x y =
          optimalQuotientModel.toAffine.negY 1 3 := by
      simpa only [P, quotientPoint, modelThreeTorsion,
        WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.some.injEq] using hvisible
    exact hcoords.1

theorem quotientW_ne_one (x : ℚ) :
    quotientW x ≠ 1 := by
  intro hw
  have hu := quotientU_add_one_ne_zero x
  dsimp only [quotientW] at hw
  field_simp [hu] at hw
  linarith

theorem xZeroThirtyFive_affine_abscissa_eq_zero {x y : ℚ}
    (hxy : IsXZeroThirtyFiveAffinePoint x y) :
    x = 0 := by
  by_contra hx
  exact quotientW_ne_one x (quotientW_eq_one_of_affinePoint hx hxy)

theorem xZeroThirtyFive_affine_rational_points {x y : ℚ}
    (hxy : IsXZeroThirtyFiveAffinePoint x y) :
    x = 0 ∧ (y = 1 ∨ y = -1) := by
  have hx := xZeroThirtyFive_affine_abscissa_eq_zero hxy
  subst x
  constructor
  · rfl
  dsimp only [IsXZeroThirtyFiveAffinePoint,
    xZeroThirtyFivePolynomial] at hxy
  norm_num at hxy
  exact hxy

end MazurTorsion.OrderThirtyFive
