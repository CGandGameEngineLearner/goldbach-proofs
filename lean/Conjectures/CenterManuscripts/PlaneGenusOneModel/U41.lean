import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.TwoIsogenyMultiples
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U30
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U40

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB12.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.X40 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveThreeIsogenyDual.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.OrderThirtyFive

open WeierstrassCurve.Affine

def veluThreeDualCandidateKernel (X : ℚ) : ℚ :=
  3 * X + 16

def veluThreeDualCandidateX (X : ℚ) : ℚ :=
  (X ^ 3 - 252 * X - 1771) /
    veluThreeDualCandidateKernel X ^ 2

def veluThreeDualCandidateDifferential (X : ℚ) : ℚ :=
  (X ^ 3 + 16 * X ^ 2 + 252 * X + 2198) /
    veluThreeDualCandidateKernel X ^ 3

def veluThreeDualCandidateY (X Y : ℚ) : ℚ :=
  ((2 * Y + 4 * X + 7) *
      veluThreeDualCandidateDifferential X -
    4 * veluThreeDualCandidateX X - 7) / 2

private def sourceCompletedPolynomial (x : ℚ) : ℚ :=
  4 * x ^ 3 + 16 * x ^ 2 + 56 * x + 49

private def targetCompletedPolynomial (X : ℚ) : ℚ :=
  4 * X ^ 3 + 16 * X ^ 2 - 504 * X - 3115

private theorem veluThreeDualCandidate_completedSquare (X : ℚ)
    (hkernel : veluThreeDualCandidateKernel X ≠ 0) :
    veluThreeDualCandidateDifferential X ^ 2 *
        targetCompletedPolynomial X =
      sourceCompletedPolynomial (veluThreeDualCandidateX X) := by
  let K : ℚ := 3 * X + 16
  let A : ℚ := X ^ 3 - 252 * X - 1771
  let B : ℚ := X ^ 3 + 16 * X ^ 2 + 252 * X + 2198
  let T : ℚ := 4 * X ^ 3 + 16 * X ^ 2 - 504 * X - 3115
  have hK : K ≠ 0 := by
    simpa only [K, veluThreeDualCandidateKernel] using hkernel
  change (B / K ^ 3) ^ 2 * T =
    4 * (A / K ^ 2) ^ 3 + 16 * (A / K ^ 2) ^ 2 +
      56 * (A / K ^ 2) + 49
  field_simp [hK]
  dsimp only [A, B, K, T]
  ring

theorem veluThreeDualCandidateKernel_ne_zero
    {X Y : ℚ}
    (hP : (veluThreeCandidateTarget.toAffine).Nonsingular X Y) :
    veluThreeDualCandidateKernel X ≠ 0 := by
  intro hkernel
  have hX : X = -16 / 3 := by
    dsimp only [veluThreeDualCandidateKernel] at hkernel
    linarith
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [veluThreeCandidateTarget, hX] at hcurve
  nlinarith [sq_nonneg (6 * Y - 43)]

theorem veluThreeDualCandidate_equation {X Y : ℚ}
    (hkernel : veluThreeDualCandidateKernel X ≠ 0)
    (hcurve : Y ^ 2 + 4 * X * Y + 7 * Y =
      X ^ 3 - 140 * X - 791) :
    threeTorsionCurve.toAffine.Equation
      (veluThreeDualCandidateX X)
      (veluThreeDualCandidateY X Y) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num [threeTorsionCurve]
  have hsource :
      (2 * Y + 4 * X + 7) ^ 2 =
        targetCompletedPolynomial X := by
    dsimp only [targetCompletedPolynomial]
    nlinarith
  have htarget :
      (2 * veluThreeDualCandidateY X Y +
          4 * veluThreeDualCandidateX X + 7) ^ 2 =
        sourceCompletedPolynomial (veluThreeDualCandidateX X) := by
    rw [← veluThreeDualCandidate_completedSquare X hkernel, ← hsource]
    simp only [veluThreeDualCandidateY]
    ring
  dsimp only [sourceCompletedPolynomial] at htarget
  nlinarith

noncomputable def veluThreeDualCandidatePoint
    {X Y : ℚ}
    (hP : (veluThreeCandidateTarget.toAffine).Nonsingular X Y) :
    threeTorsionCurve.toAffine.Point :=
  .some (veluThreeDualCandidateX X)
    (veluThreeDualCandidateY X Y)
    (threeTorsionCurve.toAffine.equation_iff_nonsingular.mp
      (veluThreeDualCandidate_equation
        (veluThreeDualCandidateKernel_ne_zero hP) (by
        have heq := hP.1
        rw [WeierstrassCurve.Affine.equation_iff] at heq
        norm_num [veluThreeCandidateTarget] at heq ⊢
        simpa only [sub_eq_add_neg] using heq)))

noncomputable def veluThreeDualCandidatePointFun :
    (veluThreeCandidateTarget.toAffine).Point →
      threeTorsionCurve.toAffine.Point
  | .zero => .zero
  | .some _ _ hP => veluThreeDualCandidatePoint hP

@[simp] theorem veluThreeDualCandidatePointFun_zero :
    veluThreeDualCandidatePointFun 0 = 0 :=
  rfl

private def veluThreeCandidateDifferential (x : ℚ) : ℚ :=
  (x ^ 3 - 28 * x - 98) / x ^ 3

private def sourceThreeDivisionCofactor (x : ℚ) : ℚ :=
  (3 * x + 7) * (x ^ 2 + 3 * x + 21)

private def sourceThreeDivisionPolynomial (x : ℚ) : ℚ :=
  x * sourceThreeDivisionCofactor x

private def tripleAbscissaNumerator (x : ℚ) : ℚ :=
  x ^ 9 - 168 * x ^ 7 - 1624 * x ^ 6 - 4704 * x ^ 5 -
    4116 * x ^ 4 + 29155 * x ^ 3 + 115248 * x ^ 2 +
    201684 * x + 117649

private def tripleAbscissa (x : ℚ) : ℚ :=
  tripleAbscissaNumerator x / sourceThreeDivisionPolynomial x ^ 2

private def tripleDifferentialCofactor (x : ℚ) : ℚ :=
  x ^ 6 + 9 * x ^ 5 + 280 * x ^ 4 + 1295 * x ^ 3 +
    3430 * x ^ 2 + 4459 * x + 2401

private def tripleDifferentialNumerator (x : ℚ) : ℚ :=
  (x ^ 3 - 28 * x - 98) *
    (x ^ 3 + 7 * x ^ 2 - 7 * x + 49) *
      tripleDifferentialCofactor x

private def tripleDifferential (x : ℚ) : ℚ :=
  tripleDifferentialNumerator x / sourceThreeDivisionPolynomial x ^ 3

private theorem veluThreeCandidate_completed {x y : ℚ}
    (hx : x ≠ 0) :
    2 * veluThreeCandidateY x y +
        4 * veluThreeCandidateX x + 7 =
      (2 * y + 4 * x + 7) * veluThreeCandidateDifferential x := by
  simp only [veluThreeCandidateY, veluThreeCandidateX,
    veluThreeCandidateDifferential]
  field_simp [hx]
  ring

private theorem veluThreeDualCandidateKernel_candidateX {x : ℚ}
    (hx : x ≠ 0) :
    veluThreeDualCandidateKernel (veluThreeCandidateX x) =
      sourceThreeDivisionCofactor x / x ^ 2 := by
  simp only [veluThreeDualCandidateKernel, veluThreeCandidateX,
    sourceThreeDivisionCofactor]
  field_simp [hx]
  ring

private theorem veluThreeDualCandidateX_candidateX {x : ℚ}
    (hx : x ≠ 0)
    (hcofactor : sourceThreeDivisionCofactor x ≠ 0) :
    veluThreeDualCandidateX (veluThreeCandidateX x) =
      tripleAbscissa x := by
  simp only [veluThreeDualCandidateX, tripleAbscissa]
  rw [veluThreeDualCandidateKernel_candidateX hx]
  simp only [veluThreeCandidateX, sourceThreeDivisionPolynomial]
  field_simp [hx, hcofactor]
  simp only [tripleAbscissaNumerator]
  ring

private theorem veluThreeDualCandidateDifferential_candidateX {x : ℚ}
    (hx : x ≠ 0)
    (hcofactor : sourceThreeDivisionCofactor x ≠ 0) :
    veluThreeDualCandidateDifferential (veluThreeCandidateX x) =
      (x ^ 3 + 7 * x ^ 2 - 7 * x + 49) *
          tripleDifferentialCofactor x /
        sourceThreeDivisionCofactor x ^ 3 := by
  simp only [veluThreeDualCandidateDifferential]
  rw [veluThreeDualCandidateKernel_candidateX hx]
  simp only [veluThreeCandidateX]
  field_simp [hx, hcofactor]
  simp only [tripleDifferentialCofactor]
  ring

private theorem veluThreeDualCandidateY_candidate_completed {x y : ℚ}
    (hx : x ≠ 0)
    (hcofactor : sourceThreeDivisionCofactor x ≠ 0) :
    2 * veluThreeDualCandidateY
          (veluThreeCandidateX x) (veluThreeCandidateY x y) +
        4 * veluThreeDualCandidateX (veluThreeCandidateX x) + 7 =
      (2 * y + 4 * x + 7) * tripleDifferential x := by
  calc
    2 * veluThreeDualCandidateY
          (veluThreeCandidateX x) (veluThreeCandidateY x y) +
        4 * veluThreeDualCandidateX (veluThreeCandidateX x) + 7 =
      (2 * veluThreeCandidateY x y +
          4 * veluThreeCandidateX x + 7) *
        veluThreeDualCandidateDifferential (veluThreeCandidateX x) := by
          simp only [veluThreeDualCandidateY]
          ring
    _ = (2 * y + 4 * x + 7) * tripleDifferential x := by
      rw [veluThreeCandidate_completed hx,
        veluThreeDualCandidateDifferential_candidateX hx hcofactor]
      simp only [veluThreeCandidateDifferential,
        tripleDifferential, tripleDifferentialNumerator,
        sourceThreeDivisionPolynomial]
      field_simp [hx, hcofactor]

private def doubleAbscissa (x : ℚ) : ℚ :=
  x * (x ^ 3 - 28 * x - 98) / sourceCompletedPolynomial x

private def doubleDifferential (x : ℚ) : ℚ :=
  (2 * x ^ 6 + 16 * x ^ 5 + 140 * x ^ 4 + 490 * x ^ 3 -
      1372 * x - 2401) /
    sourceCompletedPolynomial x ^ 2

private def tripleSecantSlopeFactor (x : ℚ) : ℚ :=
  2 * (7 * x ^ 6 + 56 * x ^ 5 + 282 * x ^ 4 + 847 * x ^ 3 +
      2352 * x ^ 2 + 3430 * x + 2401) /
    (sourceThreeDivisionPolynomial x * sourceCompletedPolynomial x)

private theorem source_completed_equation {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y) :
    (2 * y + 4 * x + 7) ^ 2 = sourceCompletedPolynomial x := by
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  norm_num [threeTorsionCurve, sourceCompletedPolynomial] at hcurve ⊢
  nlinarith

private theorem source_eq_zero_of_two_nsmul_eq_zero
    (P : threeTorsionCurve.toAffine.Point)
    (hP : (2 : ℕ) • P = 0) :
    P = 0 := by
  apply threeTorsionEquiv.injective
  rw [map_zero]
  apply eq_zero_of_two_nsmul_eq_zero
  rw [← map_nsmul, hP, map_zero]

private theorem sourceThreeDivisionCofactor_ne_zero
    {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y) :
    sourceThreeDivisionCofactor x ≠ 0 := by
  apply mul_ne_zero
  · intro hlinear
    have hx : x = -7 / 3 := by linarith
    have hcompleted := source_completed_equation hP
    norm_num [sourceCompletedPolynomial, hx] at hcompleted
    nlinarith [sq_nonneg (2 * y + 4 * x + 7)]
  · have hpositive : 0 < x ^ 2 + 3 * x + 21 := by
      nlinarith [sq_nonneg (2 * x + 3)]
    exact ne_of_gt hpositive

private theorem sourceThreeDivisionPolynomial_ne_zero
    {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    sourceThreeDivisionPolynomial x ≠ 0 :=
  mul_ne_zero hx (sourceThreeDivisionCofactor_ne_zero hP)

private theorem eval_source_Psi_three (x : ℚ) :
    Polynomial.eval x threeTorsionCurve.Ψ₃ =
      sourceThreeDivisionPolynomial x := by
  simp only [WeierstrassCurve.Ψ₃, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat, threeTorsionCurve,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    sourceThreeDivisionPolynomial, sourceThreeDivisionCofactor]
  ring

private theorem source_three_nsmul_some_ne_zero
    {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y hP ≠ 0 := by
  intro hthree
  have hroot :=
    (MazurTorsion.ThreeTorsion.three_nsmul_some_eq_zero_iff
      threeTorsionCurve hP).mp hthree
  apply sourceThreeDivisionPolynomial_ne_zero hP hx
  rwa [eval_source_Psi_three] at hroot

private theorem addX_eq_completed
    (x₁ x₂ ℓ : ℚ) :
    threeTorsionCurve.toAffine.addX x₁ x₂ ℓ =
      (2 * ℓ + 4) ^ 2 / 4 - 4 - x₁ - x₂ := by
  simp only [WeierstrassCurve.Affine.addX, threeTorsionCurve]
  ring

private theorem addY_completed
    (x₁ x₂ y₁ ℓ : ℚ) :
    2 * threeTorsionCurve.toAffine.addY x₁ x₂ y₁ ℓ +
        4 * threeTorsionCurve.toAffine.addX x₁ x₂ ℓ + 7 =
      -(2 * y₁ + 4 * x₁ + 7) -
        (2 * ℓ + 4) *
          (threeTorsionCurve.toAffine.addX x₁ x₂ ℓ - x₁) := by
  simp only [WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.addX, threeTorsionCurve]
  ring

private theorem tangent_completed_slope {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    (hy : y ≠ threeTorsionCurve.toAffine.negY x y) :
    2 * threeTorsionCurve.toAffine.slope x x y y + 4 =
      (2 * y + 4 * x + 7) *
        (6 * x ^ 2 + 16 * x + 28) /
          sourceCompletedPolynomial x := by
  let z : ℚ := 2 * y + 4 * x + 7
  let A : ℚ := 6 * x ^ 2 + 16 * x + 28
  have hz : z ≠ 0 := by
    intro hz
    apply hy
    simp only [threeTorsionCurve, WeierstrassCurve.Affine.negY]
    dsimp only [z] at hz
    linarith
  have hcompleted := source_completed_equation hP
  have hD : sourceCompletedPolynomial x ≠ 0 := by
    rw [← hcompleted]
    exact pow_ne_zero 2 hz
  have hden : y - threeTorsionCurve.toAffine.negY x y = z := by
    simp only [threeTorsionCurve, WeierstrassCurve.Affine.negY]
    dsimp only [z]
    ring
  rw [threeTorsionCurve.toAffine.slope_of_Y_ne rfl hy, hden]
  norm_num [threeTorsionCurve]
  change 2 * ((3 * x ^ 2 - 4 * y) / z) + 4 = z * A /
    sourceCompletedPolynomial x
  field_simp [hz, hD]
  dsimp only [z, A, sourceCompletedPolynomial] at hcompleted ⊢
  linear_combination
    -(6 * x ^ 2 + 16 * x + 28) * hcompleted

private theorem double_abscissa_identity {x z : ℚ}
    (hcompleted : z ^ 2 = sourceCompletedPolynomial x)
    (hD : sourceCompletedPolynomial x ≠ 0) :
    (z * ((6 * x ^ 2 + 16 * x + 28) /
        sourceCompletedPolynomial x)) ^ 2 / 4 - 4 - x - x =
      doubleAbscissa x := by
  simp only [doubleAbscissa]
  field_simp [hD]
  dsimp only [sourceCompletedPolynomial] at hcompleted ⊢
  linear_combination
    (6 * x ^ 2 + 16 * x + 28) ^ 2 *
      hcompleted

private theorem double_completed_identity (x : ℚ)
    (hD : sourceCompletedPolynomial x ≠ 0) :
    -1 - (6 * x ^ 2 + 16 * x + 28) /
        sourceCompletedPolynomial x * (doubleAbscissa x - x) =
      doubleDifferential x := by
  simp only [doubleAbscissa, doubleDifferential]
  field_simp [hD]
  simp only [sourceCompletedPolynomial]
  ring

private theorem double_abscissa_difference (x : ℚ)
    (hD : sourceCompletedPolynomial x ≠ 0) :
    x - doubleAbscissa x =
      sourceThreeDivisionPolynomial x / sourceCompletedPolynomial x := by
  simp only [doubleAbscissa]
  field_simp [hD]
  simp only [sourceCompletedPolynomial,
    sourceThreeDivisionPolynomial, sourceThreeDivisionCofactor]
  ring

private theorem double_differential_difference (x : ℚ)
    (hD : sourceCompletedPolynomial x ≠ 0) :
    1 - doubleDifferential x =
      2 * (7 * x ^ 6 + 56 * x ^ 5 + 282 * x ^ 4 + 847 * x ^ 3 +
        2352 * x ^ 2 + 3430 * x + 2401) /
          sourceCompletedPolynomial x ^ 2 := by
  simp only [doubleDifferential]
  field_simp [hD]
  simp only [sourceCompletedPolynomial]
  ring

private theorem secant_completed_slope_identity (x : ℚ)
    (hD : sourceCompletedPolynomial x ≠ 0)
    (hψ : sourceThreeDivisionPolynomial x ≠ 0) :
    (1 - doubleDifferential x) /
        (x - doubleAbscissa x) =
      tripleSecantSlopeFactor x := by
  rw [double_differential_difference x hD,
    double_abscissa_difference x hD]
  simp only [tripleSecantSlopeFactor]
  field_simp [hD, hψ]

private theorem triple_abscissa_identity {x z : ℚ}
    (hcompleted : z ^ 2 = sourceCompletedPolynomial x)
    (hD : sourceCompletedPolynomial x ≠ 0)
    (hψ : sourceThreeDivisionPolynomial x ≠ 0) :
    (z * tripleSecantSlopeFactor x) ^ 2 / 4 - 4 - x -
        doubleAbscissa x = tripleAbscissa x := by
  simp only [tripleSecantSlopeFactor, doubleAbscissa, tripleAbscissa]
  field_simp [hD, hψ]
  dsimp only [sourceCompletedPolynomial,
    sourceThreeDivisionPolynomial, sourceThreeDivisionCofactor,
    tripleAbscissaNumerator] at hcompleted ⊢
  linear_combination
    4 * (7 * x ^ 6 + 56 * x ^ 5 + 282 * x ^ 4 + 847 * x ^ 3 +
      2352 * x ^ 2 + 3430 * x + 2401) ^ 2 *
        hcompleted

private theorem triple_completed_identity (x z : ℚ)
    (hD : sourceCompletedPolynomial x ≠ 0)
    (hψ : sourceThreeDivisionPolynomial x ≠ 0) :
    -z - z * tripleSecantSlopeFactor x * (tripleAbscissa x - x) =
      z * tripleDifferential x := by
  simp only [tripleSecantSlopeFactor, tripleAbscissa,
    tripleDifferential]
  field_simp [hD, hψ]
  simp only [sourceCompletedPolynomial,
    sourceThreeDivisionPolynomial, sourceThreeDivisionCofactor,
    tripleAbscissaNumerator, tripleDifferentialNumerator,
    tripleDifferentialCofactor]
  ring

theorem veluThreeDualCandidatePointFun_candidate_some
    {x y : ℚ}
    (hP : threeTorsionCurve.toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    veluThreeDualCandidatePointFun
        (veluThreeCandidatePointFun
          (WeierstrassCurve.Affine.Point.some x y hP)) =
      (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y hP := by
  let P : threeTorsionCurve.toAffine.Point :=
    WeierstrassCurve.Affine.Point.some x y hP
  let z : ℚ := 2 * y + 4 * x + 7
  let ℓ₂ : ℚ := threeTorsionCurve.toAffine.slope x x y y
  let x₂ : ℚ := threeTorsionCurve.toAffine.addX x x ℓ₂
  let y₂ : ℚ := threeTorsionCurve.toAffine.addY x x y ℓ₂
  have hP_ne : P ≠ 0 :=
    WeierstrassCurve.Affine.Point.some_ne_zero hP
  have htwo_ne : (2 : ℕ) • P ≠ 0 := by
    intro htwo
    exact hP_ne (source_eq_zero_of_two_nsmul_eq_zero P htwo)
  have hy : y ≠ threeTorsionCurve.toAffine.negY x y := by
    intro hy
    apply htwo_ne
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
  have hP₂ : threeTorsionCurve.toAffine.Nonsingular x₂ y₂ :=
    nonsingular_add hP hP (fun hxy => hy hxy.2)
  have hdouble :
      (2 : ℕ) • P =
        WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ := by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy
  have hcompleted : z ^ 2 = sourceCompletedPolynomial x := by
    simpa only [z] using source_completed_equation hP
  have hz : z ≠ 0 := by
    intro hz
    apply hy
    simp only [threeTorsionCurve, WeierstrassCurve.Affine.negY]
    dsimp only [z] at hz
    linarith
  have hD : sourceCompletedPolynomial x ≠ 0 := by
    rw [← hcompleted]
    exact pow_ne_zero 2 hz
  have htangent :
      2 * ℓ₂ + 4 =
        z * ((6 * x ^ 2 + 16 * x + 28) /
          sourceCompletedPolynomial x) := by
    simpa only [ℓ₂, z, mul_div_assoc] using
      tangent_completed_slope hP hy
  have hx₂ : x₂ = doubleAbscissa x := by
    calc
      x₂ = (2 * ℓ₂ + 4) ^ 2 / 4 - 4 - x - x :=
        addX_eq_completed x x ℓ₂
      _ = (z * ((6 * x ^ 2 + 16 * x + 28) /
          sourceCompletedPolynomial x)) ^ 2 / 4 - 4 - x - x := by
            rw [htangent]
      _ = doubleAbscissa x :=
        double_abscissa_identity hcompleted hD
  have hz₂ : 2 * y₂ + 4 * x₂ + 7 = z * doubleDifferential x := by
    calc
      2 * y₂ + 4 * x₂ + 7 =
          -z - (2 * ℓ₂ + 4) * (x₂ - x) := by
        simpa only [x₂, y₂, z, ℓ₂] using
          addY_completed x x y ℓ₂
      _ = -z -
          (z * ((6 * x ^ 2 + 16 * x + 28) /
            sourceCompletedPolynomial x)) * (doubleAbscissa x - x) := by
        rw [htangent, hx₂]
      _ = z * (-1 - (6 * x ^ 2 + 16 * x + 28) /
          sourceCompletedPolynomial x * (doubleAbscissa x - x)) := by
        ring
      _ = z * doubleDifferential x := by
        rw [double_completed_identity x hD]
  have hψ : sourceThreeDivisionPolynomial x ≠ 0 :=
    sourceThreeDivisionPolynomial_ne_zero hP hx
  have hthree_ne : (3 : ℕ) • P ≠ 0 := by
    simpa only [P] using source_three_nsmul_some_ne_zero hP hx
  have hsec : x ≠ x₂ := by
    intro hxx₂
    rcases (WeierstrassCurve.Affine.Point.X_eq_iff).mp hxx₂ with
      heq | heq
    · have htwo_eq : (2 : ℕ) • P = P :=
        hdouble.trans heq.symm
      apply hP_ne
      calc
        P = (2 : ℕ) • P - P := by abel
        _ = P - P := by rw [htwo_eq]
        _ = 0 := sub_self P
    · apply hthree_ne
      calc
        (3 : ℕ) • P = P + (2 : ℕ) • P := by abel
        _ = P + WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ := by
          rw [hdouble]
        _ = 0 := (add_eq_zero_iff_eq_neg).2 heq
  let ℓ₃ : ℚ := threeTorsionCurve.toAffine.slope x x₂ y y₂
  have hsecant :
      2 * ℓ₃ + 4 = z * tripleSecantSlopeFactor x := by
    have hcoordinateDifference :
        2 * (y - y₂) + 4 * (x - x₂) =
          z - (2 * y₂ + 4 * x₂ + 7) := by
      dsimp only [z]
      ring
    dsimp only [ℓ₃]
    rw [threeTorsionCurve.toAffine.slope_of_X_ne hsec]
    calc
      2 * ((y - y₂) / (x - x₂)) + 4 =
          (2 * (y - y₂) + 4 * (x - x₂)) / (x - x₂) := by
        field_simp [sub_ne_zero.mpr hsec]
      _ = (z - (2 * y₂ + 4 * x₂ + 7)) / (x - x₂) := by
        rw [hcoordinateDifference]
      _ = (z - z * doubleDifferential x) /
          (x - doubleAbscissa x) := by rw [hz₂, hx₂]
      _ = z * ((1 - doubleDifferential x) /
          (x - doubleAbscissa x)) := by ring
      _ = z * tripleSecantSlopeFactor x := by
        rw [secant_completed_slope_identity x hD hψ]
  have hx₃ :
      threeTorsionCurve.toAffine.addX x x₂ ℓ₃ =
        tripleAbscissa x := by
    calc
      threeTorsionCurve.toAffine.addX x x₂ ℓ₃ =
          (2 * ℓ₃ + 4) ^ 2 / 4 - 4 - x - x₂ :=
        addX_eq_completed x x₂ ℓ₃
      _ = (z * tripleSecantSlopeFactor x) ^ 2 / 4 - 4 - x -
          doubleAbscissa x := by rw [hsecant, hx₂]
      _ = tripleAbscissa x :=
        triple_abscissa_identity hcompleted hD hψ
  have hz₃ :
      2 * threeTorsionCurve.toAffine.addY x x₂ y ℓ₃ +
          4 * threeTorsionCurve.toAffine.addX x x₂ ℓ₃ + 7 =
        z * tripleDifferential x := by
    calc
      2 * threeTorsionCurve.toAffine.addY x x₂ y ℓ₃ +
          4 * threeTorsionCurve.toAffine.addX x x₂ ℓ₃ + 7 =
        -z - (2 * ℓ₃ + 4) *
          (threeTorsionCurve.toAffine.addX x x₂ ℓ₃ - x) := by
            simpa only [z] using addY_completed x x₂ y ℓ₃
      _ = -z - z * tripleSecantSlopeFactor x *
          (tripleAbscissa x - x) := by rw [hsecant, hx₃]
      _ = z * tripleDifferential x :=
        triple_completed_identity x z hD hψ
  have htriple :
      (3 : ℕ) • P =
        WeierstrassCurve.Affine.Point.some
          (threeTorsionCurve.toAffine.addX x x₂ ℓ₃)
          (threeTorsionCurve.toAffine.addY x x₂ y ℓ₃)
          (nonsingular_add hP hP₂ (fun hxy => hsec hxy.1)) := by
    calc
      (3 : ℕ) • P = P + (2 : ℕ) • P := by abel
      _ = P + WeierstrassCurve.Affine.Point.some x₂ y₂ hP₂ := by
        rw [hdouble]
      _ = WeierstrassCurve.Affine.Point.some _ _ _ :=
        WeierstrassCurve.Affine.Point.add_of_X_ne hsec
  rw [htriple]
  simp only [veluThreeCandidatePointFun]
  rw [dif_neg hx]
  simp only [veluThreeDualCandidatePointFun,
    veluThreeDualCandidatePoint,
    WeierstrassCurve.Affine.Point.some.injEq]
  constructor
  · exact (veluThreeDualCandidateX_candidateX hx
      (sourceThreeDivisionCofactor_ne_zero hP)).trans hx₃.symm
  · have hdual := veluThreeDualCandidateY_candidate_completed
      (y := y) hx (sourceThreeDivisionCofactor_ne_zero hP)
    rw [← hz₃] at hdual
    have hxdual := veluThreeDualCandidateX_candidateX hx
      (sourceThreeDivisionCofactor_ne_zero hP)
    linarith

private theorem three_nsmul_eq_zero_of_candidate_eq_zero
    (P : threeTorsionCurve.toAffine.Point)
    (hP : veluThreeCandidatePointFun P = 0) :
    (3 : ℕ) • P = 0 := by
  rcases (veluThreeCandidatePointFun_eq_zero_iff P).mp hP with
    rfl | rfl | rfl
  · simp
  · rw [← addOrderOf_threeTorsionOrigin]
    exact addOrderOf_nsmul_eq_zero threeTorsionOrigin
  · have hT : (3 : ℕ) • threeTorsionOrigin = 0 := by
      rw [← addOrderOf_threeTorsionOrigin]
      exact addOrderOf_nsmul_eq_zero threeTorsionOrigin
    simp [hT]

theorem veluThreeDualCandidatePointFun_candidate
    (P : threeTorsionCurve.toAffine.Point) :
    veluThreeDualCandidatePointFun (veluThreeCandidatePointFun P) =
      (3 : ℕ) • P := by
  cases P with
  | zero => rfl
  | some x y hP =>
      by_cases hx : x = 0
      · have hcandidate :
            veluThreeCandidatePointFun
              (WeierstrassCurve.Affine.Point.some x y hP) = 0 := by
          simp [veluThreeCandidatePointFun, hx]
          rfl
        rw [hcandidate, veluThreeDualCandidatePointFun_zero,
          three_nsmul_eq_zero_of_candidate_eq_zero _ hcandidate]
      · exact veluThreeDualCandidatePointFun_candidate_some hP hx

end MazurTorsion.OrderThirtyFive
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.X40 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D39 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenRealCubicQuotient.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenRealCubicQuotient

noncomputable section

private def cubicPolynomialInt : Polynomial ℤ :=
  X ^ 3 - 3 * X - 1

private theorem cubicPolynomialInt_monic : cubicPolynomialInt.Monic := by
  simp only [cubicPolynomialInt]
  monicity <;> norm_num

private theorem cubicPolynomialInt_mod_two :
    cubicPolynomialInt.map (Int.castRingHom (ZMod 2)) =
      (X ^ 3 + X + 1 : Polynomial (ZMod 2)) := by
  have hthree : (3 : ZMod 2) = 1 := by decide
  have hnegOne : (-1 : ZMod 2) = 1 := by decide
  ext n
  simp [cubicPolynomialInt, coeff_X_pow, coeff_X, coeff_one]
  split_ifs <;> try omega
  all_goals try rw [hthree]
  all_goals simp only [sub_zero, zero_sub, add_zero, zero_add]
  all_goals rw [hnegOne]

private theorem cubicPolynomial_mod_two_irreducible :
    Irreducible (X ^ 3 + X + 1 : Polynomial (ZMod 2)) := by
  have hdegree : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
    compute_degree
    decide
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (p := (X ^ 3 + X + 1 : Polynomial (ZMod 2))) ?_ ?_
  · rw [hdegree]
    norm_num
  · intro z
    unfold Polynomial.IsRoot
    rw [eval_add, eval_add, eval_pow, eval_X, eval_one]
    fin_cases z
    · change ¬ ((0 : ZMod 2) ^ 3 + 0 + 1 = 0)
      decide
    · change ¬ ((1 : ZMod 2) ^ 3 + 1 + 1 = 0)
      decide

private theorem cubicPolynomialInt_irreducible :
    Irreducible cubicPolynomialInt := by
  apply cubicPolynomialInt_monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 2))
  simpa only [cubicPolynomialInt_mod_two] using
    cubicPolynomial_mod_two_irreducible

def cubicPolynomial : Polynomial ℚ :=
  X ^ 3 - 3 * X - 1

private theorem cubicPolynomial_eq_map_int :
    cubicPolynomialInt.map (algebraMap ℤ ℚ) = cubicPolynomial := by
  norm_num [cubicPolynomialInt, cubicPolynomial]

theorem cubicPolynomial_irreducible : Irreducible cubicPolynomial := by
  rw [← cubicPolynomial_eq_map_int]
  exact
    (cubicPolynomialInt_monic.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ)).mp cubicPolynomialInt_irreducible

instance cubicPolynomial_irreducibleFact :
    Fact (Irreducible cubicPolynomial) :=
  ⟨cubicPolynomial_irreducible⟩

abbrev K := AdjoinRoot cubicPolynomial

def tau : K :=
  AdjoinRoot.root cubicPolynomial

theorem tau_cubic : tau ^ 3 = 3 * tau + 1 := by
  have h : AdjoinRoot.mk cubicPolynomial cubicPolynomial = 0 :=
    AdjoinRoot.mk_self
  change
    AdjoinRoot.mk cubicPolynomial (X ^ 3 - 3 * X - 1 : Polynomial ℚ) = 0 at h
  rw [map_sub, map_sub, map_pow, map_mul,
    map_ofNat, map_one, AdjoinRoot.mk_X] at h
  have h' : tau ^ 3 - 3 * tau - 1 = 0 := by
    simpa only [tau] using h
  linear_combination h'

private theorem tau_pow_four : tau ^ 4 = 3 * tau ^ 2 + tau := by
  calc
    tau ^ 4 = tau * tau ^ 3 := by ring
    _ = 3 * tau ^ 2 + tau := by rw [tau_cubic]; ring

private theorem tau_pow_five : tau ^ 5 = tau ^ 2 + 9 * tau + 3 := by
  calc
    tau ^ 5 = tau * tau ^ 4 := by ring
    _ = tau * (3 * tau ^ 2 + tau) := by rw [tau_pow_four]
    _ = 3 * tau ^ 3 + tau ^ 2 := by ring
    _ = tau ^ 2 + 9 * tau + 3 := by rw [tau_cubic]; ring

private theorem tau_pow_six : tau ^ 6 = 9 * tau ^ 2 + 6 * tau + 1 := by
  calc
    tau ^ 6 = tau * tau ^ 5 := by ring
    _ = tau * (tau ^ 2 + 9 * tau + 3) := by rw [tau_pow_five]
    _ = tau ^ 3 + 9 * tau ^ 2 + 3 * tau := by ring
    _ = 9 * tau ^ 2 + 6 * tau + 1 := by rw [tau_cubic]; ring

private theorem tau_pow_seven : tau ^ 7 = 6 * tau ^ 2 + 28 * tau + 9 := by
  calc
    tau ^ 7 = tau * tau ^ 6 := by ring
    _ = tau * (9 * tau ^ 2 + 6 * tau + 1) := by rw [tau_pow_six]
    _ = 9 * tau ^ 3 + 6 * tau ^ 2 + tau := by ring
    _ = 6 * tau ^ 2 + 28 * tau + 9 := by rw [tau_cubic]; ring

private theorem tau_pow_eight : tau ^ 8 = 28 * tau ^ 2 + 27 * tau + 6 := by
  calc
    tau ^ 8 = tau * tau ^ 7 := by ring
    _ = tau * (6 * tau ^ 2 + 28 * tau + 9) := by rw [tau_pow_seven]
    _ = 6 * tau ^ 3 + 28 * tau ^ 2 + 9 * tau := by ring
    _ = 28 * tau ^ 2 + 27 * tau + 6 := by rw [tau_cubic]; ring

private theorem tau_pow_nine : tau ^ 9 = 27 * tau ^ 2 + 90 * tau + 28 := by
  calc
    tau ^ 9 = tau * tau ^ 8 := by ring
    _ = tau * (28 * tau ^ 2 + 27 * tau + 6) := by rw [tau_pow_eight]
    _ = 28 * tau ^ 3 + 27 * tau ^ 2 + 6 * tau := by ring
    _ = 27 * tau ^ 2 + 90 * tau + 28 := by rw [tau_cubic]; ring

private theorem tau_pow_ten : tau ^ 10 = 90 * tau ^ 2 + 109 * tau + 27 := by
  calc
    tau ^ 10 = tau * tau ^ 9 := by ring
    _ = tau * (27 * tau ^ 2 + 90 * tau + 28) := by rw [tau_pow_nine]
    _ = 27 * tau ^ 3 + 90 * tau ^ 2 + 28 * tau := by ring
    _ = 90 * tau ^ 2 + 109 * tau + 27 := by rw [tau_cubic]; ring

private theorem tau_pow_eleven : tau ^ 11 = 109 * tau ^ 2 + 297 * tau + 90 := by
  calc
    tau ^ 11 = tau * tau ^ 10 := by ring
    _ = tau * (90 * tau ^ 2 + 109 * tau + 27) := by rw [tau_pow_ten]
    _ = 90 * tau ^ 3 + 109 * tau ^ 2 + 27 * tau := by ring
    _ = 109 * tau ^ 2 + 297 * tau + 90 := by rw [tau_cubic]; ring

private theorem tau_pow_twelve : tau ^ 12 = 297 * tau ^ 2 + 417 * tau + 109 := by
  calc
    tau ^ 12 = tau * tau ^ 11 := by ring
    _ = tau * (109 * tau ^ 2 + 297 * tau + 90) := by rw [tau_pow_eleven]
    _ = 109 * tau ^ 3 + 297 * tau ^ 2 + 90 * tau := by ring
    _ = 297 * tau ^ 2 + 417 * tau + 109 := by rw [tau_cubic]; ring

private theorem tau_pow_thirteen : tau ^ 13 = 417 * tau ^ 2 + 1000 * tau + 297 := by
  calc
    tau ^ 13 = tau * tau ^ 12 := by ring
    _ = tau * (297 * tau ^ 2 + 417 * tau + 109) := by rw [tau_pow_twelve]
    _ = 297 * tau ^ 3 + 417 * tau ^ 2 + 109 * tau := by ring
    _ = 417 * tau ^ 2 + 1000 * tau + 297 := by rw [tau_cubic]; ring

private theorem tau_pow_fourteen : tau ^ 14 = 1000 * tau ^ 2 + 1548 * tau + 417 := by
  calc
    tau ^ 14 = tau * tau ^ 13 := by ring
    _ = tau * (417 * tau ^ 2 + 1000 * tau + 297) := by rw [tau_pow_thirteen]
    _ = 417 * tau ^ 3 + 1000 * tau ^ 2 + 297 * tau := by ring
    _ = 1000 * tau ^ 2 + 1548 * tau + 417 := by rw [tau_cubic]; ring

private theorem tau_pow_fifteen : tau ^ 15 = 1548 * tau ^ 2 + 3417 * tau + 1000 := by
  calc
    tau ^ 15 = tau * tau ^ 14 := by ring
    _ = tau * (1000 * tau ^ 2 + 1548 * tau + 417) := by rw [tau_pow_fourteen]
    _ = 1000 * tau ^ 3 + 1548 * tau ^ 2 + 417 * tau := by ring
    _ = 1548 * tau ^ 2 + 3417 * tau + 1000 := by rw [tau_cubic]; ring

private theorem tau_pow_sixteen : tau ^ 16 = 3417 * tau ^ 2 + 5644 * tau + 1548 := by
  calc
    tau ^ 16 = tau * tau ^ 15 := by ring
    _ = tau * (1548 * tau ^ 2 + 3417 * tau + 1000) := by rw [tau_pow_fifteen]
    _ = 1548 * tau ^ 3 + 3417 * tau ^ 2 + 1000 * tau := by ring
    _ = 3417 * tau ^ 2 + 5644 * tau + 1548 := by rw [tau_cubic]; ring

private theorem tau_pow_seventeen : tau ^ 17 = 5644 * tau ^ 2 + 11799 * tau + 3417 := by
  calc
    tau ^ 17 = tau * tau ^ 16 := by ring
    _ = tau * (3417 * tau ^ 2 + 5644 * tau + 1548) := by rw [tau_pow_sixteen]
    _ = 3417 * tau ^ 3 + 5644 * tau ^ 2 + 1548 * tau := by ring
    _ = 5644 * tau ^ 2 + 11799 * tau + 3417 := by rw [tau_cubic]; ring

private theorem tau_pow_eighteen : tau ^ 18 = 11799 * tau ^ 2 + 20349 * tau + 5644 := by
  calc
    tau ^ 18 = tau * tau ^ 17 := by ring
    _ = tau * (5644 * tau ^ 2 + 11799 * tau + 3417) := by rw [tau_pow_seventeen]
    _ = 5644 * tau ^ 3 + 11799 * tau ^ 2 + 3417 * tau := by ring
    _ = 11799 * tau ^ 2 + 20349 * tau + 5644 := by rw [tau_cubic]; ring

def quotientCurve : WeierstrassCurve K :=
  ⟨1, tau ^ 2 + tau - 3, tau ^ 2 + tau - 1,
    -tau ^ 2 + 4, -tau - 2⟩

theorem quotientCurve_discriminant : quotientCurve.Δ = -2 := by
  norm_num [quotientCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination
    (-16 * tau ^ 7 - 80 * tau ^ 6 - 103 * tau ^ 5 + 124 * tau ^ 4 +
      483 * tau ^ 3 + 545 * tau ^ 2 + 284 * tau + 61) *
      (tau_cubic)

instance quotientCurve_isElliptic : quotientCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, quotientCurve_discriminant]
  norm_num

def quotientD (x : ℚ) : K :=
  (x : K) + 2 * tau ^ 2 - tau - 6

def quotientX (x : ℚ) : K :=
  ((2 * tau + 1) ^ 2 / 12) *
      (quotientD x / ((x : K) + tau)) ^ 2 -
    (4 * tau ^ 2 + 4 * tau - 11) / 12

def quotientY (x y : ℚ) : K :=
  -(tau * (tau + 1) / 2) * (y : K) / ((x : K) + tau) ^ 3 -
    (quotientX x + tau ^ 2 + tau - 1) / 2

theorem rational_add_tau_ne_zero (x : ℚ) : (x : K) + tau ≠ 0 := by
  intro h
  have htau : tau = -(x : K) := eq_neg_of_add_eq_zero_right h
  have htauc : tau ^ 3 - 3 * tau - 1 = 0 := by
    linear_combination tau_cubic
  rw [htau] at htauc
  have hxrel : (-x) ^ 3 - 3 * (-x) - 1 = 0 := by
    exact_mod_cast htauc
  have hroot : cubicPolynomial.IsRoot (-x) := by
    simpa [cubicPolynomial, Polynomial.IsRoot] using hxrel
  have hdegree : cubicPolynomial.natDegree = 3 := by
    simp only [cubicPolynomial]
    compute_degree!
  exact cubicPolynomial_irreducible.not_isRoot_of_natDegree_ne_one
    (by omega) hroot

theorem quotient_equation_of_den_ne
    {x y : ℚ} (hden : (x : K) + tau ≠ 0)
    (hcurve : y ^ 2 =
      MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial x) :
    quotientY x y ^ 2 + quotientX x * quotientY x y +
        (tau ^ 2 + tau - 1) * quotientY x y =
      quotientX x ^ 3 + (tau ^ 2 + tau - 3) * quotientX x ^ 2 +
        (-tau ^ 2 + 4) * quotientX x - tau - 2 := by
  simp only [MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial] at hcurve
  have hcurveK : (y : K) ^ 2 =
      1 - (x : K) * 2 + (x : K) ^ 2 * 5 - (x : K) ^ 3 * 10 +
        (x : K) ^ 4 * 10 - (x : K) ^ 5 * 4 + (x : K) ^ 6 := by
    have hcurveK' := congrArg (algebraMap ℚ K) hcurve
    push_cast at hcurveK'
    ring_nf at hcurveK' ⊢
    exact hcurveK'
  unfold quotientY quotientX quotientD
  field_simp [hden]
  ring_nf
  rw [hcurveK]
  simp only [tau_pow_eighteen, tau_pow_sixteen,
    tau_pow_fifteen, tau_pow_fourteen, tau_pow_thirteen, tau_pow_twelve,
    tau_pow_eleven, tau_pow_ten, tau_pow_nine, tau_pow_eight,
    tau_pow_seven, tau_pow_six, tau_pow_five, tau_pow_four, tau_cubic]
  ring

theorem quotient_equation
    {x y : ℚ}
    (hcurve : y ^ 2 =
      MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial x) :
    quotientY x y ^ 2 + quotientX x * quotientY x y +
        (tau ^ 2 + tau - 1) * quotientY x y =
      quotientX x ^ 3 + (tau ^ 2 + tau - 3) * quotientX x ^ 2 +
        (-tau ^ 2 + 4) * quotientX x - tau - 2 :=
  quotient_equation_of_den_ne (rational_add_tau_ne_zero x) hcurve

def quotientPoint (x y : ℚ)
    (hcurve : y ^ 2 =
      MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial x) :
    quotientCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (quotientX x) (quotientY x y) <|
    quotientCurve.toAffine.equation_iff_nonsingular.mp <| by
      rw [WeierstrassCurve.Affine.equation_iff]
      simpa [quotientCurve, sub_eq_add_neg, add_assoc] using quotient_equation hcurve

def rationalModel : WeierstrassCurve K :=
  ⟨1, -1, 1, 25, 1⟩

def rationalModelX (X : K) : K :=
  9 * X + 3 * tau ^ 2 + 3 * tau - 8

def rationalModelY (X Y : K) : K :=
  27 * Y + 9 * X + 12 * tau ^ 2 + 12 * tau - 10

theorem rationalModel_equation
    {X Y : K}
    (hcurve : Y ^ 2 + X * Y + (tau ^ 2 + tau - 1) * Y =
      X ^ 3 + (tau ^ 2 + tau - 3) * X ^ 2 +
        (-tau ^ 2 + 4) * X - tau - 2) :
    rationalModelY X Y ^ 2 + rationalModelX X * rationalModelY X Y +
        rationalModelY X Y =
      rationalModelX X ^ 3 - rationalModelX X ^ 2 +
        25 * rationalModelX X + 1 := by
  have hy2 : Y ^ 2 =
      X ^ 3 + (tau ^ 2 + tau - 3) * X ^ 2 +
          (-tau ^ 2 + 4) * X - tau - 2 - X * Y -
        (tau ^ 2 + tau - 1) * Y := by
    linear_combination hcurve
  simp only [rationalModelX, rationalModelY]
  ring_nf at hy2 ⊢
  rw [hy2]
  ring_nf
  simp only [tau_pow_six, tau_pow_five, tau_pow_four, tau_cubic]
  ring

theorem rationalModel_equation_of_sextic
    {x y : ℚ}
    (hcurve : y ^ 2 =
      MazurTorsion.Kubert.orderEighteenHyperellipticPolynomial x) :
    rationalModelY (quotientX x) (quotientY x y) ^ 2 +
        rationalModelX (quotientX x) *
          rationalModelY (quotientX x) (quotientY x y) +
        rationalModelY (quotientX x) (quotientY x y) =
      rationalModelX (quotientX x) ^ 3 -
        rationalModelX (quotientX x) ^ 2 +
        25 * rationalModelX (quotientX x) + 1 :=
  rationalModel_equation (quotient_equation hcurve)

end

end MazurTorsion.XOneEighteenRealCubicQuotient
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D39 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyTwentyFour === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

open TwoIsogeny
open TwoTorsionNormalization

private lemma targetOrigin_addOrderOf
    (a b : ℚ) [(sourceCurve a b).IsElliptic] :
    addOrderOf (targetOrigin a b) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply addOrderOf_eq_prime
  · simpa only [two_nsmul] using targetOrigin_add_self a b
  · exact targetOrigin_ne_zero a b

theorem no_rational_point_of_order_twenty
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : E.toAffine.Point) :
    addOrderOf Q ≠ 20 := by
  intro hQ
  let T : E.toAffine.Point := (10 : ℕ) • Q
  have hTorder : addOrderOf T = 2 := by
    dsimp only [T]
    rw [addOrderOf_nsmul' Q (by norm_num), hQ]
    norm_num
  obtain ⟨D⟩ :=
    TwoTorsionNormalization.exists_data_of_order_two E T hTorder
  letI := D.source_isElliptic
  let Q₀ := D.sourcePullback Q
  have hQ₀order : addOrderOf Q₀ = 20 := by
    dsimp only [Q₀]
    rw [D.addOrderOf_sourcePullback, hQ]
  have hmid :
      (10 : ℕ) • Q₀ = sourceOrigin D.a D.b := by
    dsimp only [Q₀]
    apply D.nsmul_sourcePullback_eq_sourceOrigin
    rfl
  obtain ⟨C, hCorder, hindependent⟩ :=
    exists_order_ten_image_independent Q₀ hQ₀order hmid
  obtain ⟨f, hf⟩ :=
    IndependentCyclicGenerators.exists_embedding
      (targetOrigin D.a D.b) C
      (targetOrigin_addOrderOf D.a D.b) 10 hCorder
      hindependent
  exact
    (forbidsEmbedding_zmod_two_prod_ten
      (targetCurve D.a D.b)) f hf

theorem no_rational_point_of_order_twenty_four
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : E.toAffine.Point) :
    addOrderOf Q ≠ 24 := by
  intro hQ
  let T : E.toAffine.Point := (12 : ℕ) • Q
  have hTorder : addOrderOf T = 2 := by
    dsimp only [T]
    rw [addOrderOf_nsmul' Q (by norm_num), hQ]
    norm_num
  obtain ⟨D⟩ :=
    TwoTorsionNormalization.exists_data_of_order_two E T hTorder
  letI := D.source_isElliptic
  let Q₀ := D.sourcePullback Q
  have hQ₀order : addOrderOf Q₀ = 24 := by
    dsimp only [Q₀]
    rw [D.addOrderOf_sourcePullback, hQ]
  have hmid :
      (12 : ℕ) • Q₀ = sourceOrigin D.a D.b := by
    dsimp only [Q₀]
    apply D.nsmul_sourcePullback_eq_sourceOrigin
    rfl
  obtain ⟨C, hCorder, hindependent⟩ :=
    exists_order_twelve_image_independent Q₀ hQ₀order hmid
  obtain ⟨f, hf⟩ :=
    IndependentCyclicGenerators.exists_embedding
      (targetOrigin D.a D.b) C
      (targetOrigin_addOrderOf D.a D.b) 12 hCorder
      hindependent
  exact
    (forbidsEmbedding_zmod_two_prod_twelve
      (targetCurve D.a D.b)) f hf

theorem rationalPoint_addOrderOf_ne_twenty
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 20 := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  exact no_rational_point_of_order_twenty (E⁄ℚ) Q

theorem rationalPoint_addOrderOf_ne_twenty_four
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 24 := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  exact no_rational_point_of_order_twenty_four (E⁄ℚ) Q

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyTwentyFour === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NEval0 === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingCertificateEval0.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

namespace MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal

private lemma eval_0 (d : ℚ) : EvalCertificate d 0 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_1 (d : ℚ) : EvalCertificate d 1 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_2 (d : ℚ) : EvalCertificate d 2 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_3 (d : ℚ) : EvalCertificate d 3 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

theorem evalBlock0 (d : ℚ) (i : Fin 4) :
    EvalCertificate d ((i : ℚ) + 0) := by
  fin_cases i
  · simpa using eval_0 d
  · simpa using eval_1 d
  · simpa using eval_2 d
  · simpa using eval_3 d

end MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NEval0 === -/
