import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.IndependentCyclicGenerators
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.ChooseForm
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U17
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.TateFactors
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U31
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U34
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U35
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U36
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U37

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB10.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFourteenModel === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

def orderFourteenModelDenominator (b c : ℚ) : ℚ :=
  (b - c) * tateSevenAux b c

def orderFourteenModelNumerator (b c : ℚ) : ℚ :=
  tateSevenYNumerator b c + (b - c) * tateSevenAux b c

def orderFourteenModelT (b c : ℚ) : ℚ :=
  tateSevenYNumerator b c / orderFourteenModelDenominator b c

def orderFourteenModelS (b c : ℚ) : ℚ :=
  -c ^ 2 * orderFourteenModelNumerator b c /
    ((b - c) ^ 2 * tateSevenAux b c)

def orderFourteenModelU (b c : ℚ) : ℚ :=
  4 * orderFourteenModelNumerator b c /
    orderFourteenModelDenominator b c

def orderFourteenModelV (b c : ℚ) : ℚ :=
  4 * orderFourteenModelNumerator b c *
      (b - c - 2 * c ^ 2) /
    ((b - c) ^ 2 * tateSevenAux b c)

private def orderFourteenRatioPolynomial (r c : ℚ) : ℚ :=
  -c ^ 4 * r +
    c ^ 3 * (-r ^ 3 + 4 * r ^ 2 - 3 * r) +
    c ^ 2 * (5 * r ^ 4 - 16 * r ^ 3 + 17 * r ^ 2 - 6 * r) +
    c * (-6 * r ^ 5 + 25 * r ^ 4 - 40 * r ^ 3 +
      30 * r ^ 2 - 10 * r + 1) +
    r ^ 6 - 5 * r ^ 5 + 10 * r ^ 4 - 10 * r ^ 3 + 5 * r ^ 2 - r

private def orderFourteenRatioSevenY (r c : ℚ) : ℚ :=
  -c ^ 2 + c * (r - 1) + (r - 1) ^ 3

private def orderFourteenRatioNumerator (r c : ℚ) : ℚ :=
  -c ^ 2 - c * r ^ 2 + 2 * c * r - c +
    3 * r ^ 3 - 8 * r ^ 2 + 7 * r - 2

private def orderFourteenRatioSevenYLinear (r c : ℚ) : ℚ :=
  -c * r ^ 2 - c * r + c + 3 * r ^ 3 - 5 * r ^ 2 + 2 * r

private def orderFourteenRatioNumeratorLinear (r c : ℚ) : ℚ :=
  -2 * c * r ^ 2 - c * r + c + 5 * r ^ 3 - 8 * r ^ 2 + 3 * r

private lemma model_denominator_ne_zero
    {b c : ℚ} (hbc : b ≠ c) (hC : tateSevenAux b c ≠ 0) :
    orderFourteenModelDenominator b c ≠ 0 := by
  exact mul_ne_zero (sub_ne_zero.mpr hbc) hC

private lemma ratio_polynomial_eq_zero
    {b c : ℚ} (hc : c ≠ 0)
    (hpoly : orderFourteenPolynomial b c = 0) :
    orderFourteenRatioPolynomial (b / c) c = 0 := by
  have hscale :
      c ^ 6 * orderFourteenRatioPolynomial (b / c) c =
        orderFourteenPolynomial b c := by
    simp only [orderFourteenRatioPolynomial, orderFourteenPolynomial,
      tateSixNumerator, tateSevenAux, tateSevenYNumerator]
    field_simp [hc]
    ring
  apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 6 hc)
  rw [hscale, hpoly]

private lemma ratio_seven_y_ne_zero
    {r c : ℚ} (hr : r ≠ 1)
    (hpoly : orderFourteenRatioPolynomial r c = 0) :
    orderFourteenRatioSevenY r c ≠ 0 := by
  intro hD
  have hdivision :
      orderFourteenRatioPolynomial r c -
          (c ^ 2 * r + c * r ^ 3 - 3 * c * r ^ 2 + 2 * c * r -
            3 * r ^ 4 + 9 * r ^ 3 - 9 * r ^ 2 + 3 * r) *
            orderFourteenRatioSevenY r c =
        (r - 1) ^ 4 * orderFourteenRatioSevenYLinear r c := by
    simp only [orderFourteenRatioPolynomial, orderFourteenRatioSevenY,
      orderFourteenRatioSevenYLinear]
    ring
  rw [hpoly, hD] at hdivision
  norm_num at hdivision
  have hlinear : orderFourteenRatioSevenYLinear r c = 0 :=
    hdivision.resolve_left (sub_ne_zero.mpr hr)
  have hfinal :
      (r ^ 2 + r - 1) ^ 2 * orderFourteenRatioSevenY r c -
          (c * r ^ 2 + c * r - c + 2 * r ^ 3 - 5 * r ^ 2 +
            4 * r - 1) * orderFourteenRatioSevenYLinear r c =
        (r - 1) ^ 7 := by
    simp only [orderFourteenRatioSevenY,
      orderFourteenRatioSevenYLinear]
    ring
  rw [hD, hlinear] at hfinal
  norm_num at hfinal
  exact pow_ne_zero 7 (sub_ne_zero.mpr hr) hfinal.symm

private lemma ratio_numerator_ne_zero
    {r c : ℚ} (hr : r ≠ 1)
    (hpoly : orderFourteenRatioPolynomial r c = 0) :
    orderFourteenRatioNumerator r c ≠ 0 := by
  intro hR
  have hdivision :
      orderFourteenRatioPolynomial r c -
          (c ^ 2 * r - 2 * c * r ^ 2 + 2 * c * r +
            2 * r ^ 3 - 4 * r ^ 2 + 2 * r) *
            orderFourteenRatioNumerator r c =
        -(r - 1) ^ 3 * orderFourteenRatioNumeratorLinear r c := by
    simp only [orderFourteenRatioPolynomial, orderFourteenRatioNumerator,
      orderFourteenRatioNumeratorLinear]
    ring
  rw [hpoly, hR] at hdivision
  norm_num at hdivision
  have hlinear : orderFourteenRatioNumeratorLinear r c = 0 :=
    hdivision.resolve_left (sub_ne_zero.mpr hr)
  have hfinal :
      (r + 1) ^ 2 * (2 * r - 1) ^ 2 *
            orderFourteenRatioNumerator r c -
          (2 * c * r ^ 2 + c * r - c + 2 * r ^ 4 + 2 * r ^ 3 -
            9 * r ^ 2 + 6 * r - 1) *
            orderFourteenRatioNumeratorLinear r c =
        2 * (r - 1) ^ 7 := by
    simp only [orderFourteenRatioNumerator,
      orderFourteenRatioNumeratorLinear]
    ring
  rw [hR, hlinear] at hfinal
  norm_num at hfinal
  exact (sub_ne_zero.mpr hr) hfinal

private lemma ratio_seven_y_scale
    {b c : ℚ} (hc : c ≠ 0) :
    c ^ 3 * orderFourteenRatioSevenY (b / c) c =
      tateSevenYNumerator b c := by
  simp only [orderFourteenRatioSevenY, tateSevenYNumerator]
  field_simp [hc]
  ring

private lemma ratio_numerator_scale
    {b c : ℚ} (hc : c ≠ 0) :
    c ^ 3 * orderFourteenRatioNumerator (b / c) c =
      orderFourteenModelNumerator b c := by
  simp only [orderFourteenRatioNumerator, orderFourteenModelNumerator,
    tateSevenYNumerator, tateSevenAux]
  field_simp [hc]
  ring

private lemma ratio_ne_one
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c) :
    b / c ≠ 1 := by
  intro h
  apply hbc
  field_simp [hc] at h
  exact h

theorem tateSevenYNumerator_ne_of_orderFourteenPolynomial
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c)
    (hpoly : orderFourteenPolynomial b c = 0) :
    tateSevenYNumerator b c ≠ 0 := by
  intro hD
  have hscale := ratio_seven_y_scale (b := b) (c := c) hc
  have hratio : orderFourteenRatioSevenY (b / c) c = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 hc)
    rw [hscale, hD]
  exact
    (ratio_seven_y_ne_zero (ratio_ne_one hc hbc)
      (ratio_polynomial_eq_zero hc hpoly)) hratio

theorem orderFourteenModelNumerator_ne_zero
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c)
    (hpoly : orderFourteenPolynomial b c = 0) :
    orderFourteenModelNumerator b c ≠ 0 := by
  intro hR
  have hscale := ratio_numerator_scale (b := b) (c := c) hc
  have hratio : orderFourteenRatioNumerator (b / c) c = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 3 hc)
    rw [hscale, hR]
  exact
    (ratio_numerator_ne_zero (ratio_ne_one hc hbc)
      (ratio_polynomial_eq_zero hc hpoly)) hratio

private lemma model_bridge_identity (b c : ℚ) :
    b * (c ^ 2 + c - b) ^ 2 *
        (tateSevenYNumerator b c +
          (b - c) * tateSevenAux b c) -
      (b - c) ^ 2 * tateSevenAux b c * tateSixNumerator b c =
        orderFourteenPolynomial b c := by
  simp only [tateSevenYNumerator, tateSevenAux, tateSixNumerator,
    orderFourteenPolynomial]
  ring

private lemma seven_y_sub_aux_identity (b c : ℚ) :
    tateSevenYNumerator b c - (b - c) * tateSevenAux b c =
      (c ^ 2 + c - b) * tateSixNumerator b c := by
  simp only [tateSevenYNumerator, tateSevenAux, tateSixNumerator]
  ring

private def orderFourteenModelCofactor (b c : ℚ) : ℚ :=
  3 * b ^ 3 - b ^ 2 * c ^ 2 - 8 * b ^ 2 * c +
    2 * b * c ^ 3 + 7 * b * c ^ 2 -
    c ^ 5 - c ^ 4 - 2 * c ^ 3

private lemma model_equation_identity
    (b c : ℚ) (hbc : b ≠ c) :
    orderFourteenModelS b c ^ 2 +
          orderFourteenModelS b c * orderFourteenModelT b c +
          orderFourteenModelS b c -
          orderFourteenModelT b c ^ 3 +
          orderFourteenModelT b c =
      (b - c ^ 2 - c) * orderFourteenModelCofactor b c *
          orderFourteenPolynomial b c /
        ((b - c) ^ 4 * tateSevenAux b c ^ 3) := by
  have hd : b - c ≠ 0 := sub_ne_zero.mpr hbc
  simp only [orderFourteenModelS, orderFourteenModelT,
    orderFourteenModelNumerator, orderFourteenModelDenominator,
    orderFourteenModelCofactor,
    orderFourteenPolynomial, tateSixNumerator, tateSevenAux,
    tateSevenYNumerator]
  field_simp [hd]
  ring

theorem orderFourteenModel_plane_equation
    {b c : ℚ} (hbc : b ≠ c)
    (hpoly : orderFourteenPolynomial b c = 0) :
    orderFourteenModelS b c ^ 2 +
        orderFourteenModelS b c * orderFourteenModelT b c +
        orderFourteenModelS b c =
      orderFourteenModelT b c ^ 3 - orderFourteenModelT b c := by
  have hid := model_equation_identity b c hbc
  rw [hpoly] at hid
  norm_num at hid
  linarith

theorem orderFourteenModelU_eq
    {b c : ℚ} (hbc : b ≠ c) (hC : tateSevenAux b c ≠ 0) :
    orderFourteenModelU b c = 4 * (orderFourteenModelT b c + 1) := by
  have hd : b - c ≠ 0 := sub_ne_zero.mpr hbc
  simp only [orderFourteenModelU, orderFourteenModelT,
    orderFourteenModelNumerator, orderFourteenModelDenominator]
  field_simp [hd, hC]

theorem orderFourteenModelV_eq
    {b c : ℚ} (hbc : b ≠ c) (hC : tateSevenAux b c ≠ 0) :
    orderFourteenModelV b c =
      4 * (2 * orderFourteenModelS b c +
        orderFourteenModelT b c + 1) := by
  have hd : b - c ≠ 0 := sub_ne_zero.mpr hbc
  simp only [orderFourteenModelV, orderFourteenModelS,
    orderFourteenModelT, orderFourteenModelNumerator,
    orderFourteenModelDenominator]
  field_simp [hd, hC]
  ring

theorem orderFourteenModelV_eq_tate_formula
    {b c : ℚ} (hb : b ≠ 0) (hbc : b ≠ c)
    (hA : c ^ 2 + c - b ≠ 0)
    (hC : tateSevenAux b c ≠ 0)
    (hpoly : orderFourteenPolynomial b c = 0) :
    orderFourteenModelV b c =
      4 * (b - 2 * c ^ 2 - c) * tateSixNumerator b c /
        (b * (c ^ 2 + c - b) ^ 2) := by
  have hd : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hbridge := model_bridge_identity b c
  rw [hpoly] at hbridge
  have hdenLeft :
      (b - c) ^ 2 * tateSevenAux b c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hd) hC
  have hdenRight :
      b * (c ^ 2 + c - b) ^ 2 ≠ 0 :=
    mul_ne_zero hb (pow_ne_zero 2 hA)
  simp only [orderFourteenModelV, orderFourteenModelNumerator]
  rw [div_eq_div_iff hdenLeft hdenRight]
  linear_combination
    4 * (b - c - 2 * c ^ 2) * hbridge

theorem orderFourteenModel_curve_equation
    {b c : ℚ} (hbc : b ≠ c) (hC : tateSevenAux b c ≠ 0)
    (hpoly : orderFourteenPolynomial b c = 0) :
    orderFourteenModelV b c ^ 2 =
      orderFourteenModelU b c *
        (orderFourteenModelU b c ^ 2 -
          11 * orderFourteenModelU b c + 32) := by
  rw [orderFourteenModelU_eq hbc hC, orderFourteenModelV_eq hbc hC]
  have hplane := orderFourteenModel_plane_equation hbc hpoly
  linear_combination 64 * hplane

theorem orderFourteenModel_nonsingular
    {b c : ℚ} (hbc : b ≠ c) (hC : tateSevenAux b c ≠ 0)
    (hpoly : orderFourteenPolynomial b c = 0) :
    MazurTorsion.XOneFourteen.curve.toAffine.Nonsingular
      (orderFourteenModelU b c) (orderFourteenModelV b c) := by
  apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num [MazurTorsion.XOneFourteen.curve]
  linear_combination orderFourteenModel_curve_equation hbc hC hpoly

theorem orderFourteenModelU_ne_zero
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c)
    (hC : tateSevenAux b c ≠ 0)
    (hpoly : orderFourteenPolynomial b c = 0) :
    orderFourteenModelU b c ≠ 0 := by
  have hR := orderFourteenModelNumerator_ne_zero hc hbc hpoly
  exact div_ne_zero (mul_ne_zero (by norm_num) hR)
    (model_denominator_ne_zero hbc hC)

theorem orderFourteenModelU_ne_four
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c)
    (hC : tateSevenAux b c ≠ 0)
    (hpoly : orderFourteenPolynomial b c = 0) :
    orderFourteenModelU b c ≠ 4 := by
  have hD :=
    tateSevenYNumerator_ne_of_orderFourteenPolynomial hc hbc hpoly
  have hden := model_denominator_ne_zero hbc hC
  intro hU
  simp only [orderFourteenModelU] at hU
  have hcleared := (div_eq_iff hden).mp hU
  have hDzero : tateSevenYNumerator b c = 0 := by
    simp only [orderFourteenModelNumerator,
      orderFourteenModelDenominator] at hcleared
    linarith
  exact hD hDzero

theorem orderFourteenModelU_ne_eight
    {b c : ℚ} (hbc : b ≠ c)
    (hA : c ^ 2 + c - b ≠ 0)
    (hB : tateSixNumerator b c ≠ 0)
    (hC : tateSevenAux b c ≠ 0) :
    orderFourteenModelU b c ≠ 8 := by
  have hden := model_denominator_ne_zero hbc hC
  intro hU
  simp only [orderFourteenModelU] at hU
  have hcleared := (div_eq_iff hden).mp hU
  have hsub :
      tateSevenYNumerator b c -
          (b - c) * tateSevenAux b c = 0 := by
    simp only [orderFourteenModelNumerator,
      orderFourteenModelDenominator] at hcleared
    linarith
  have hfactor := seven_y_sub_aux_identity b c
  have hzero :
      (c ^ 2 + c - b) * tateSixNumerator b c = 0 := by
    rw [← hfactor]
    exact hsub
  exact (mul_ne_zero hA hB) hzero

theorem orderFourteenModelU_not_visible
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c)
    (hA : c ^ 2 + c - b ≠ 0)
    (hB : tateSixNumerator b c ≠ 0)
    (hC : tateSevenAux b c ≠ 0)
    (hpoly : orderFourteenPolynomial b c = 0) :
    orderFourteenModelU b c ≠ 0 ∧
      orderFourteenModelU b c ≠ 4 ∧
      orderFourteenModelU b c ≠ 8 := by
  exact ⟨orderFourteenModelU_ne_zero hc hbc hC hpoly,
    orderFourteenModelU_ne_four hc hbc hC hpoly,
    orderFourteenModelU_ne_eight hbc hA hB hC⟩

theorem orderFourteenModel_of_admissible
    {b c : ℚ} (hc : c ≠ 0) (hbc : b ≠ c)
    (hA : c ^ 2 + c - b ≠ 0)
    (hB : tateSixNumerator b c ≠ 0)
    (hC : tateSevenAux b c ≠ 0)
    (hpoly : orderFourteenPolynomial b c = 0) :
    MazurTorsion.XOneFourteen.curve.toAffine.Nonsingular
        (orderFourteenModelU b c) (orderFourteenModelV b c) ∧
      orderFourteenModelU b c ≠ 0 ∧
      orderFourteenModelU b c ≠ 4 ∧
      orderFourteenModelU b c ≠ 8 := by
  refine ⟨orderFourteenModel_nonsingular hbc hC hpoly, ?_⟩
  exact orderFourteenModelU_not_visible hc hbc hA hB hC hpoly

theorem exists_orderFourteenModel_of_exact_order
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) (hQ : addOrderOf Q = 14) :
    ∃ b c : ℚ,
      MazurTorsion.XOneFourteen.curve.toAffine.Nonsingular
          (orderFourteenModelU b c) (orderFourteenModelV b c) ∧
        orderFourteenModelU b c ≠ 0 ∧
        orderFourteenModelU b c ≠ 4 ∧
        orderFourteenModelU b c ≠ 8 := by
  obtain ⟨b, c, _u, _hu, _hb, hc, hbc, hA, hB, hC, hpoly, _hdisc⟩ :=
    exists_tateOrderFourteen_certificate E Q hQ
  exact ⟨b, c, orderFourteenModel_of_admissible
    hc hbc hA hB hC hpoly⟩

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFourteenModel === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.X38 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveQuotientReduction.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve

namespace MazurTorsion.OrderThirtyFive

open WeierstrassCurve.Affine
  IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum
open MazurTorsion.IntegerPrimeSpecialization

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem modelRedCurve_isElliptic
    {p : ℕ} [Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ optimalQuotientModelIntegral.Δ) :
    (redCurve (integerPrime p)
      optimalQuotientModelIntegral).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  change
    (optimalQuotientModelIntegral.map
      (algebraMap ℤ
        (ℤ ⧸ (integerPrime p).asIdeal))).Δ ≠ 0
  rwa [Ne, WeierstrassCurve.map_Δ,
    Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem,
    integerPrime_asIdeal,
    Ideal.mem_span_singleton]

instance :
    (redCurve atThree
      optimalQuotientModelIntegral).IsElliptic :=
  modelRedCurve_isElliptic
    (by norm_num [optimalQuotientModelIntegral_discriminant])

def optimalQuotientModelModThree : WeierstrassCurve (ZMod 3) :=
  ⟨0, 1, 1, 9, 1⟩

instance : optimalQuotientModelModThree.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

private theorem modelBaseChange_modThree :
    ((optimalQuotientModelIntegral.toAffine ⁄ (ZMod 3)) :
      WeierstrassCurve _).toAffine =
        optimalQuotientModelModThree.toAffine := by
  ext <;> decide +kernel

noncomputable def modelReducedPointEquiv :
    (redCurve atThree
        optimalQuotientModelIntegral).Point ≃+
      optimalQuotientModelModThree.toAffine.Point :=
  (Point.mapEquiv
      (W' := optimalQuotientModelIntegral.toAffine)
      residueThreeAlgEquiv).trans
    (Point.congr modelBaseChange_modThree)

noncomputable instance :
    Finite
      (redCurve atThree
        optimalQuotientModelIntegral).Point :=
  .of_equiv optimalQuotientModelModThree.toAffine.Point
    modelReducedPointEquiv.symm.toEquiv

theorem card_modelRedCurve_three :
    Nat.card
      (redCurve atThree
        optimalQuotientModelIntegral).Point = 3 := by
  calc
    Nat.card
        (redCurve atThree
          optimalQuotientModelIntegral).Point =
        Fintype.card optimalQuotientModelModThree.toAffine.Point :=
      (Nat.card_congr modelReducedPointEquiv.toEquiv).trans
        Nat.card_eq_fintype_card
    _ = 3 := by decide

noncomputable def modelTorsionReduction :
    AddCommGroup.torsion optimalQuotientModel.toAffine.Point →+
      (redCurve atThree
        optimalQuotientModelIntegral).Point :=
  (redHom atThree
      map_optimalQuotientModelIntegral).comp
    (AddSubgroup.subtype
      (AddCommGroup.torsion
        optimalQuotientModel.toAffine.Point))

theorem modelTorsionReduction_injective :
    Function.Injective modelTorsionReduction := by
  intro P Q hPQ
  change
    redHom atThree
        map_optimalQuotientModelIntegral
        (P : optimalQuotientModel.toAffine.Point) =
      redHom atThree
        map_optimalQuotientModelIntegral
        (Q : optimalQuotientModel.toAffine.Point) at hPQ
  let D : AddCommGroup.torsion
      optimalQuotientModel.toAffine.Point := P - Q
  have hDred :
      red atThree
          map_optimalQuotientModelIntegral
          (D : optimalQuotientModel.toAffine.Point) = 0 := by
    change
      redHom atThree
          map_optimalQuotientModelIntegral
          ((P : optimalQuotientModel.toAffine.Point) - Q) = 0
    rw [map_sub, hPQ, sub_self]
  have hDzero : (D : optimalQuotientModel.toAffine.Point) = 0 :=
    eq_zero_of_isOfFinAddOrder_of_red_eq_zero
      atThree map_optimalQuotientModelIntegral
      (by decide) three_mem_atThree
      three_not_mem_atThree_pow_two D.property hDred
  apply Subtype.ext
  exact sub_eq_zero.mp hDzero

noncomputable instance modelTorsion_finite :
    Finite
      (AddCommGroup.torsion
        optimalQuotientModel.toAffine.Point) :=
  Finite.of_injective modelTorsionReduction
    modelTorsionReduction_injective

theorem optimalQuotientModel_torsion_card_le_three :
    Nat.card
      (AddCommGroup.torsion
        optimalQuotientModel.toAffine.Point) ≤ 3 := by
  calc
    Nat.card
        (AddCommGroup.torsion
          optimalQuotientModel.toAffine.Point) ≤
        Nat.card
          (redCurve atThree
            optimalQuotientModelIntegral).Point :=
      Nat.card_le_card_of_injective modelTorsionReduction
        modelTorsionReduction_injective
    _ = 3 := card_modelRedCurve_three

def modelTorsionGenerator :
    AddCommGroup.torsion optimalQuotientModel.toAffine.Point :=
  ⟨modelThreeTorsion,
    addOrderOf_pos_iff.mp (by
      rw [addOrderOf_modelThreeTorsion]
      norm_num)⟩

private theorem three_nsmul_modelTorsionGenerator :
    (3 : ℕ) • modelTorsionGenerator = 0 := by
  apply Subtype.ext
  change (3 : ℕ) • modelThreeTorsion = 0
  rw [← addOrderOf_modelThreeTorsion]
  exact addOrderOf_nsmul_eq_zero modelThreeTorsion

def modelTorsionZModHom :
    ZMod 3 →+
      AddCommGroup.torsion optimalQuotientModel.toAffine.Point :=
  MazurTorsion.IndependentCyclicGenerators.zmodHom
    3 modelTorsionGenerator
    three_nsmul_modelTorsionGenerator

private theorem addOrderOf_modelTorsionGenerator :
    addOrderOf modelTorsionGenerator = 3 := by
  rw [← addOrderOf_injective
    (AddSubgroup.subtype
      (AddCommGroup.torsion
        optimalQuotientModel.toAffine.Point))
    (AddSubgroup.subtype_injective _)
    modelTorsionGenerator]
  exact addOrderOf_modelThreeTorsion

theorem modelTorsionZModHom_injective :
    Function.Injective modelTorsionZModHom :=
  MazurTorsion.IndependentCyclicGenerators.zmodHom_injective
    3 modelTorsionGenerator
    three_nsmul_modelTorsionGenerator
    addOrderOf_modelTorsionGenerator

theorem optimalQuotientModel_torsion_card_eq_three :
    Nat.card
      (AddCommGroup.torsion
        optimalQuotientModel.toAffine.Point) = 3 := by
  apply le_antisymm optimalQuotientModel_torsion_card_le_three
  simpa using
    Nat.card_le_card_of_injective modelTorsionZModHom
      modelTorsionZModHom_injective

noncomputable def optimalQuotientModelTorsionEquiv :
    ZMod 3 ≃+
      AddCommGroup.torsion optimalQuotientModel.toAffine.Point :=
  AddEquiv.ofBijective modelTorsionZModHom
    (modelTorsionZModHom_injective.bijective_of_nat_card_le
      (by
        rw [optimalQuotientModel_torsion_card_eq_three]
        simp))

theorem torsion_point_eq_visible_multiple
    (P : optimalQuotientModel.toAffine.Point)
    (hP : IsOfFinAddOrder P) :
    ∃ z : ZMod 3,
      P = ((optimalQuotientModelTorsionEquiv z :
        AddCommGroup.torsion
          optimalQuotientModel.toAffine.Point) :
            optimalQuotientModel.toAffine.Point) := by
  let Ptors : AddCommGroup.torsion
      optimalQuotientModel.toAffine.Point := ⟨P, hP⟩
  exact ⟨optimalQuotientModelTorsionEquiv.symm Ptors,
    congrArg Subtype.val
      (optimalQuotientModelTorsionEquiv.apply_symm_apply Ptors).symm⟩

theorem torsion_point_eq_zsmul_modelThreeTorsion
    (P : optimalQuotientModel.toAffine.Point)
    (hP : IsOfFinAddOrder P) :
    ∃ n : ℤ, P = n • modelThreeTorsion := by
  let Ptors : AddCommGroup.torsion
      optimalQuotientModel.toAffine.Point := ⟨P, hP⟩
  obtain ⟨z, hz⟩ := optimalQuotientModelTorsionEquiv.surjective Ptors
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨n, ?_⟩
  have hzval := congrArg Subtype.val hz
  change
    ((modelTorsionZModHom (n : ZMod 3) :
        AddCommGroup.torsion optimalQuotientModel.toAffine.Point) :
      optimalQuotientModel.toAffine.Point) = P at hzval
  simp only [modelTorsionZModHom,
    MazurTorsion.IndependentCyclicGenerators.zmodHom_intCast] at hzval
  change n • modelThreeTorsion = P at hzval
  exact hzval.symm

theorem eq_zero_of_two_nsmul_eq_zero
    (P : optimalQuotientModel.toAffine.Point)
    (hP : (2 : ℕ) • P = 0) :
    P = 0 := by
  have hfin : IsOfFinAddOrder P :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨2, by norm_num, hP⟩
  obtain ⟨z, hz⟩ := torsion_point_eq_visible_multiple P hfin
  have hzTwo :
      (2 : ℕ) •
          (optimalQuotientModelTorsionEquiv z :
            AddCommGroup.torsion
              optimalQuotientModel.toAffine.Point) = 0 := by
    apply Subtype.ext
    simpa [← hz] using hP
  have hsource : (2 : ℕ) • z = 0 := by
    apply optimalQuotientModelTorsionEquiv.injective
    rw [map_nsmul, hzTwo, map_zero]
  have hz0 : z = 0 := by
    have hthree : (3 : ℕ) • z = 0 := by
      calc
        (3 : ℕ) • z = (3 : ZMod 3) • z :=
          (Nat.cast_smul_eq_nsmul (ZMod 3) 3 z).symm
        _ = 0 := by
          rw [show (3 : ZMod 3) = 0 by decide, zero_smul]
    calc
      z = (3 : ℕ) • z - (2 : ℕ) • z := by abel
      _ = 0 := by rw [hthree, hsource]; simp
  rw [hz, hz0, map_zero]
  rfl

end MazurTorsion.OrderThirtyFive
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.X38 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyOne === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

theorem no_orderTwentyOne_exceptional_t₃
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (h21 : addOrderOf P = 21)
    {t₃ : ℚ}
    (hlink : (t₃ + 27) * (t₃ + 3) ^ 3 * E.Δ = E.c₄ ^ 3 * t₃)
    (hval : t₃ = -18 ∨ t₃ = -81 / 2 ∨ t₃ = -1152 ∨
      t₃ = -81 / 128) : False := by
  obtain ⟨d, u, hd0, hd1, hu, h00₇, e₇, -, hdisc₇, hc₄₇⟩ :=
    orderTwentyOne_tate_package E P h21
  have hscale :
      ∀ p q : ℚ, q * E.c₄ ^ 3 = p * E.Δ →
        q * (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 =
          p * (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ := by
    intro p q hpq
    calc
      q * (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).c₄ ^ 3 =
          q * (u ^ 4 * E.c₄) ^ 3 := by rw [hc₄₇]
      _ = u ^ 12 * (q * E.c₄ ^ 3) := by ring
      _ = u ^ 12 * (p * E.Δ) := by rw [hpq]
      _ = p * (u ^ 12 * E.Δ) := by ring
      _ = p * (tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ := by
        rw [hdisc₇]
  rcases hval with rfl | rfl | rfl | rfl
  · exact no_seven_family_j_first d
      (hscale 3375 2 (by linear_combination (1 / 9 : ℚ) * hlink))
  · exact no_seven_family_j_second d
      (hscale (-140625) 8 (by linear_combination (16 / 81 : ℚ) * hlink))
  · exact no_seven_family_j_third d
      (hscale (-189613868625) 128
        (by linear_combination (1 / 9 : ℚ) * hlink))
  · exact no_seven_family_j_fourth d
      (hscale (-1159088625) 2097152
        (by linear_combination (268435456 / 81 : ℚ) * hlink))

theorem no_rational_point_of_order_twentyOne
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (P : E.toAffine.Point) (h21 : addOrderOf P = 21) : False := by
  obtain ⟨t₃, t₇, ht₃0, ht₇0, hpair, h3link, -⟩ :=
    exists_hauptmodulPair_of_order_twentyOne E P h21
  have hcases :=
    MazurTorsion.XZeroTwentyOne.hauptmodulPair_t₃_cases
      ht₃0 ht₇0 hpair
  apply no_orderTwentyOne_exceptional_t₃ E P h21 h3link
  tauto

theorem rationalPoint_addOrderOf_ne_twentyOne
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 21 := by
  haveI : (E⁄ℚ).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ ℚ)).IsElliptic
  intro hQ
  exact no_rational_point_of_order_twentyOne (E⁄ℚ) Q hQ

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentyOne === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction === -/
section
theorem Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzTateTwentyFiveObstruction : (by
  classical
  exact ∀ b c : ℚ, let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩; b ≠ 0 → W.Δ ≠ 0 → let step : ℚ × ℚ → ℚ × ℚ := fun p => let m := p.2 / p.1; let x := m^2 + (1-c)*m + b - p.1; (x,b-(m+1-c)*x); let X : ℕ → ℚ := fun i => ((step^[i]) (b,b*c)).1; ¬ ((∀ i : ℕ, i ≤ 10 → X i ≠ 0) ∧ X 10 = X (10+1))) := by
  intro b c W hb hΔ step X he
  obtain ⟨a,d,ha,hd,hc,hv⟩ := M25.factors b c hb hΔ he
  obtain ⟨x,y,hxy,hc',hx,hy,hv'⟩ := M25.choose_form ha hd hc hv
  exact M25.Cyclo.norm_end hxy hc' hx hy hv' (M25.quintic_height hxy hc' hv')
end

/- === END Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFifteen === -/
section
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.Kubert

theorem no_rational_point_of_order_fifteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 15 := by
  intro hQ
  obtain ⟨b, c, hmodel, hU0, hU4⟩ :=
    exists_orderFifteenModel_of_exact_order E Q hQ
  rcases XOneFifteen.point_abscissa_eq_zero_or_four hmodel with h | h
  · exact hU0 h
  · exact hU4 h

theorem rationalPoint_addOrderOf_ne_fifteen
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (Q : (E⁄ℚ).Point) :
    addOrderOf Q ≠ 15 :=
  no_rational_point_of_order_fifteen E Q

end MazurTorsion.Kubert
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderFifteen === -/
