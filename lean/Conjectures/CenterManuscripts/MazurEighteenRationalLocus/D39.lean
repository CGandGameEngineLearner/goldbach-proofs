import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D38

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
