import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.NaiveHeightDescent
import Conjectures.CenterManuscripts.MazurCompositeExclusions.OrderTwentySeven
import Conjectures.CenterManuscripts.MazurCompositeExclusions.RatNorthcott
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U08
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U31
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U35
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U39
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U40
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U41
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U60

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB13.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D77 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenQuotientThreeTorsion.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial WeierstrassCurve
open scoped WeierstrassCurve.Affine

namespace MazurTorsion.XOneEighteenQuotientThreeTorsion

noncomputable section

open MazurTorsion.XOneEighteenRealCubicQuotient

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

private theorem coefficientPolynomial_map_factorization :
    cubicPolynomial.map (algebraMap ℚ K) =
      (X - C tau) * (X - C (tau ^ 2 - tau - 2)) *
        (X - C (-tau ^ 2 + 2)) := by
  change ((X ^ 3 - 3 * X - 1 : Polynomial ℚ).map
    (algebraMap ℚ K)) = _
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_ofNat, Polynomial.map_one, map_X]
  have hsum :
      tau + (tau ^ 2 - tau - 2) + (-tau ^ 2 + 2) = 0 := by
    ring
  have hpairs :
      tau * (tau ^ 2 - tau - 2) + tau * (-tau ^ 2 + 2) +
        (tau ^ 2 - tau - 2) * (-tau ^ 2 + 2) = -3 := by
    ring_nf
    simp only [tau_pow_four, tau_cubic]
    ring
  have hprod :
      tau * (tau ^ 2 - tau - 2) * (-tau ^ 2 + 2) = 1 := by
    ring_nf
    simp only [tau_pow_five, tau_pow_four, tau_cubic]
    ring
  calc
    (X ^ 3 - 3 * X - 1 : Polynomial K) =
        X ^ 3 - C (tau + (tau ^ 2 - tau - 2) + (-tau ^ 2 + 2)) * X ^ 2 +
          C (tau * (tau ^ 2 - tau - 2) + tau * (-tau ^ 2 + 2) +
            (tau ^ 2 - tau - 2) * (-tau ^ 2 + 2)) * X -
          C (tau * (tau ^ 2 - tau - 2) * (-tau ^ 2 + 2)) := by
      rw [hsum, hpairs, hprod]
      norm_num
      rw [C_ofNat]
      ring
    _ = (X - C tau) * (X - C (tau ^ 2 - tau - 2)) *
        (X - C (-tau ^ 2 + 2)) := by
      simp only [C_add, C_sub, C_neg, C_mul]
      ring

private theorem coefficientPolynomial_splits :
    (cubicPolynomial.map (algebraMap ℚ K)).Splits := by
  rw [coefficientPolynomial_map_factorization]
  exact ((Splits.X_sub_C tau).mul
    (Splits.X_sub_C (tau ^ 2 - tau - 2))).mul
      (Splits.X_sub_C (-tau ^ 2 + 2))

private theorem tau_mem_coefficientPolynomial_rootSet :
    tau ∈ cubicPolynomial.rootSet K := by
  rw [mem_rootSet_of_ne cubicPolynomial_irreducible.ne_zero]
  simp only [Polynomial.aeval_def, cubicPolynomial, eval₂_sub, eval₂_X_pow,
    eval₂_mul, eval₂_X, eval₂_ofNat, eval₂_one]
  linear_combination tau_cubic

private instance coefficientField_isSplittingField :
    Polynomial.IsSplittingField ℚ K cubicPolynomial where
  splits' := coefficientPolynomial_splits
  adjoin_rootSet' := by
    apply top_unique
    calc
      ⊤ = Algebra.adjoin ℚ ({tau} : Set K) :=
        (AdjoinRoot.adjoinRoot_eq_top (f := cubicPolynomial)).symm
      _ ≤ Algebra.adjoin ℚ (cubicPolynomial.rootSet K) := by
        apply Algebra.adjoin_mono
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        simpa only [hz] using tau_mem_coefficientPolynomial_rootSet

private instance coefficientField_normal : Normal ℚ K :=
  Normal.of_isSplittingField cubicPolynomial

private theorem finrank_coefficientField : Module.finrank ℚ K = 3 := by
  calc
    Module.finrank ℚ K = cubicPolynomial.natDegree :=
      (AdjoinRoot.powerBasis cubicPolynomial_irreducible.ne_zero).finrank
    _ = 3 := by
      simp only [cubicPolynomial]
      compute_degree!

private def negThreePolynomial : Polynomial ℚ :=
  X ^ 2 + 3

private theorem negThreePolynomial_monic : negThreePolynomial.Monic := by
  simp only [negThreePolynomial]
  monicity
  norm_num

private theorem negThreePolynomial_natDegree :
    negThreePolynomial.natDegree = 2 := by
  simp only [negThreePolynomial]
  compute_degree!

private theorem negThreePolynomial_irreducible :
    Irreducible negThreePolynomial := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (p := negThreePolynomial) ?_ ?_
  · rw [negThreePolynomial_natDegree]
    norm_num
  · intro z
    unfold Polynomial.IsRoot
    simp only [negThreePolynomial, eval_add, eval_pow, eval_X,
      eval_ofNat]
    nlinarith [sq_nonneg z]

private theorem no_square_root_neg_three (z : K) : z ^ 2 ≠ -3 := by
  intro hz
  have hsplits :
      (negThreePolynomial.map (algebraMap ℚ K)).Splits := by
    apply Splits.of_natDegree_eq_two (x := z)
    · rw [negThreePolynomial_monic.natDegree_map]
      exact negThreePolynomial_natDegree
    · rw [eval_map_algebraMap]
      simp only [negThreePolynomial, Polynomial.aeval_def, eval₂_add,
        eval₂_X_pow, eval₂_ofNat]
      linear_combination hz
  have hdvd :=
    negThreePolynomial_irreducible.natDegree_dvd_finrank hsplits
  rw [negThreePolynomial_natDegree, finrank_coefficientField] at hdvd
  norm_num at hdvd

private def depressedPolynomialInt : Polynomial ℤ :=
  X ^ 3 + 6 * X - 2

private theorem depressedPolynomialInt_monic :
    depressedPolynomialInt.Monic := by
  simp only [depressedPolynomialInt]
  monicity <;> norm_num

private theorem depressedPolynomialInt_mod_seven :
    depressedPolynomialInt.map (Int.castRingHom (ZMod 7)) =
      (X ^ 3 + 6 * X - 2 : Polynomial (ZMod 7)) := by
  norm_num [depressedPolynomialInt]

private theorem depressedPolynomial_mod_seven_irreducible :
    Irreducible (X ^ 3 + 6 * X - 2 : Polynomial (ZMod 7)) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hdegree :
      (X ^ 3 + 6 * X - 2 : Polynomial (ZMod 7)).natDegree = 3 := by
    compute_degree <;> norm_num
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (p := (X ^ 3 + 6 * X - 2 : Polynomial (ZMod 7))) ?_ ?_
  · rw [hdegree]
    norm_num
  · intro z
    unfold Polynomial.IsRoot
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
    fin_cases z
    · change ¬ ((0 : ZMod 7) ^ 3 + 6 * 0 - 2 = 0)
      decide
    · change ¬ ((1 : ZMod 7) ^ 3 + 6 * 1 - 2 = 0)
      decide
    · change ¬ ((2 : ZMod 7) ^ 3 + 6 * 2 - 2 = 0)
      decide
    · change ¬ ((3 : ZMod 7) ^ 3 + 6 * 3 - 2 = 0)
      decide
    · change ¬ ((4 : ZMod 7) ^ 3 + 6 * 4 - 2 = 0)
      decide
    · change ¬ ((5 : ZMod 7) ^ 3 + 6 * 5 - 2 = 0)
      decide
    · change ¬ ((6 : ZMod 7) ^ 3 + 6 * 6 - 2 = 0)
      decide

private theorem depressedPolynomialInt_irreducible :
    Irreducible depressedPolynomialInt := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply depressedPolynomialInt_monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 7))
  simpa only [depressedPolynomialInt_mod_seven] using
    depressedPolynomial_mod_seven_irreducible

private def depressedPolynomial : Polynomial ℚ :=
  X ^ 3 + 6 * X - 2

private theorem depressedPolynomial_eq_map_int :
    depressedPolynomialInt.map (algebraMap ℤ ℚ) =
      depressedPolynomial := by
  norm_num [depressedPolynomialInt, depressedPolynomial]

private theorem depressedPolynomial_monic : depressedPolynomial.Monic := by
  simp only [depressedPolynomial]
  monicity <;> norm_num

private theorem depressedPolynomial_natDegree :
    depressedPolynomial.natDegree = 3 := by
  simp only [depressedPolynomial]
  compute_degree!

private theorem depressedPolynomial_irreducible :
    Irreducible depressedPolynomial := by
  rw [← depressedPolynomial_eq_map_int]
  exact
    (depressedPolynomialInt_monic.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ)).mp depressedPolynomialInt_irreducible

private def depressedCubic : Cubic ℚ :=
  ⟨1, 0, 6, -2⟩

private theorem depressedCubic_toPoly :
    depressedCubic.toPoly = depressedPolynomial := by
  simp [depressedCubic, depressedPolynomial, Cubic.toPoly,
    ← Polynomial.C_ofNat, sub_eq_add_neg]

private theorem depressedCubic_discriminant :
    depressedCubic.discr = -972 := by
  norm_num [depressedCubic, Cubic.discr]

private theorem depressedPolynomial_no_root (z : K) :
    Polynomial.eval z (depressedPolynomial.map (algebraMap ℚ K)) ≠ 0 := by
  intro hz
  have hmin : depressedPolynomial = minpoly ℚ z := by
    apply minpoly.eq_of_irreducible_of_monic depressedPolynomial_irreducible
    · change Polynomial.eval₂ (algebraMap ℚ K) z depressedPolynomial = 0
      rw [← eval_map]
      exact hz
    · exact depressedPolynomial_monic
  have hsplits :
      (depressedPolynomial.map (algebraMap ℚ K)).Splits := by
    rw [hmin]
    exact Normal.splits coefficientField_normal z
  have hsplitsCubic :
      (depressedCubic.toPoly.map (algebraMap ℚ K)).Splits := by
    rwa [depressedCubic_toPoly]
  have ha : depressedCubic.a ≠ 0 := by
    norm_num [depressedCubic]
  obtain ⟨a, b, c, hroots⟩ :=
    (Cubic.splits_iff_roots_eq_three
      (P := depressedCubic) (φ := algebraMap ℚ K) ha).mp
        hsplitsCubic
  have hdisc := Cubic.discr_eq_prod_three_roots
    (P := depressedCubic) (φ := algebraMap ℚ K)
    (x := a) (y := b) (z := c) ha hroots
  rw [depressedCubic_discriminant] at hdisc
  let w : K :=
    algebraMap ℚ K depressedCubic.a *
      algebraMap ℚ K depressedCubic.a *
        (a - b) * (a - c) * (b - c)
  have hw : w ^ 2 = (-972 : K) := by
    dsimp only [w]
    simpa using hdisc.symm
  apply no_square_root_neg_three (w / 18)
  calc
    (w / 18) ^ 2 = w ^ 2 / 324 := by ring
    _ = (-972 : K) / 324 := by rw [hw]
    _ = -3 := by norm_num

private theorem tangent_forces_three_division
    {a₁ a₂ a₃ a₄ a₆ x y slope : K}
    (hcurve :
      y ^ 2 + a₁ * x * y + a₃ * y =
        x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
    (hslope :
      slope * (2 * y + a₁ * x + a₃) =
        3 * x ^ 2 + 2 * a₂ * x + a₄ - a₁ * y)
    (hx : slope ^ 2 + a₁ * slope - a₂ - 3 * x = 0) :
    3 * x ^ 4 + (a₁ ^ 2 + 4 * a₂) * x ^ 3 +
      3 * (a₁ * a₃ + 2 * a₄) * x ^ 2 +
      3 * (a₃ ^ 2 + 4 * a₆) * x +
      (a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ +
        a₂ * a₃ ^ 2 - a₄ ^ 2) = 0 := by
  linear_combination
    -(2 * y + a₁ * x + a₃) ^ 2 * hx +
    ((3 * x ^ 2 + 2 * a₂ * x + a₄ - a₁ * y) +
      slope * (2 * y + a₁ * x + a₃) +
      a₁ * (2 * y + a₁ * x + a₃)) * hslope -
    (a₁ ^ 2 + 4 * a₂ + 12 * x) * hcurve

private theorem eval_psi_three_eq_zero_of_three_nsmul
    {x y : K} (hP : quotientCurve.toAffine.Nonsingular x y)
    (hthree : (3 : ℕ) •
      WeierstrassCurve.Affine.Point.some x y hP = 0) :
    Polynomial.eval x quotientCurve.toAffine.Ψ₃ = 0 := by
  let P := WeierstrassCurve.Affine.Point.some x y hP
  have hthree' : (2 : ℕ) • P + P = 0 := by
    simpa [P, three_nsmul, two_nsmul, add_assoc] using hthree
  have hdouble : (2 : ℕ) • P = -P := by
    exact eq_neg_of_add_eq_zero_left (G := quotientCurve.toAffine.Point) hthree'
  have hy : y ≠ quotientCurve.toAffine.negY x y := by
    intro hy
    have htwo : (2 : ℕ) • P = 0 := by
      change (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hP = 0
      rw [two_nsmul,
        WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy]
    have hzero : P = 0 := by
      rw [htwo, zero_add P] at hthree'
      exact hthree'
    exact WeierstrassCurve.Affine.Point.some_ne_zero hP hzero
  let slope := quotientCurve.toAffine.slope x x y y
  have hadd :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hP) hy
  have hxcoord : quotientCurve.toAffine.addX x x slope = x := by
    have hsum : P + P = -P := by
      simpa [two_nsmul] using hdouble
    have hsome := hadd.symm.trans hsum
    exact (WeierstrassCurve.Affine.Point.some.inj hsome).1
  have hslope :
      slope * (2 * y + quotientCurve.toAffine.a₁ * x +
        quotientCurve.toAffine.a₃) =
      3 * x ^ 2 + 2 * quotientCurve.toAffine.a₂ * x +
        quotientCurve.toAffine.a₄ - quotientCurve.toAffine.a₁ * y := by
    have hden : y - quotientCurve.toAffine.negY x y =
        2 * y + quotientCurve.toAffine.a₁ * x +
          quotientCurve.toAffine.a₃ := by
      simp only [WeierstrassCurve.Affine.negY]
      ring
    dsimp [slope]
    rw [← hden, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  have hx : slope ^ 2 + quotientCurve.toAffine.a₁ * slope -
      quotientCurve.toAffine.a₂ - 3 * x = 0 := by
    simp only [WeierstrassCurve.Affine.addX] at hxcoord
    linear_combination hxcoord
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  have hpsi := tangent_forces_three_division hcurve hslope hx
  simp only [WeierstrassCurve.Ψ₃, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring_nf at hpsi ⊢
  exact hpsi

private theorem quotientCurve_psi_three_factorization (x : K) :
    Polynomial.eval x quotientCurve.toAffine.Ψ₃ =
      (3 * x + tau ^ 2 + tau - 2) *
        ((x + (tau ^ 2 + tau - 3) / 3) ^ 3 +
          (2 / 3) * (x + (tau ^ 2 + tau - 3) / 3) - 2 / 27) := by
  simp only [WeierstrassCurve.Ψ₃, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    quotientCurve, WeierstrassCurve.toAffine]
  ring_nf
  simp only [tau_pow_eight, tau_pow_seven, tau_pow_six, tau_pow_five,
    tau_pow_four, tau_cubic]
  ring

private theorem linear_factor_impossible
    {x y : K} (hP : quotientCurve.toAffine.Nonsingular x y)
    (hlinear : 3 * x + tau ^ 2 + tau - 2 = 0) : False := by
  have hx : x = (2 - tau ^ 2 - tau) / 3 := by
    linear_combination (1 / 3 : K) * hlinear
  have hcurve := hP.1
  rw [WeierstrassCurve.Affine.equation_iff] at hcurve
  have hdisc :
      (x + (tau ^ 2 + tau - 1)) ^ 2 +
        4 * (x ^ 3 + (tau ^ 2 + tau - 3) * x ^ 2 +
          (-tau ^ 2 + 4) * x - tau - 2) = (-1 / 3 : K) := by
    rw [hx]
    ring_nf
    simp only [tau_pow_six, tau_pow_five, tau_pow_four, tau_cubic]
    ring
  have hsquare :
      (2 * y + x + (tau ^ 2 + tau - 1)) ^ 2 = (-1 / 3 : K) := by
    calc
      (2 * y + x + (tau ^ 2 + tau - 1)) ^ 2 =
          4 * (y ^ 2 + x * y + (tau ^ 2 + tau - 1) * y) +
            (x + (tau ^ 2 + tau - 1)) ^ 2 := by ring
      _ = 4 * (x ^ 3 + (tau ^ 2 + tau - 3) * x ^ 2 +
            (-tau ^ 2 + 4) * x - tau - 2) +
            (x + (tau ^ 2 + tau - 1)) ^ 2 := by
          rw [show y ^ 2 + x * y + (tau ^ 2 + tau - 1) * y =
            x ^ 3 + (tau ^ 2 + tau - 3) * x ^ 2 +
              (-tau ^ 2 + 4) * x - tau - 2 by
            simpa [quotientCurve, sub_eq_add_neg, add_assoc] using hcurve]
      _ = -1 / 3 := by linear_combination hdisc
  apply no_square_root_neg_three
    (3 * (2 * y + x + (tau ^ 2 + tau - 1)))
  calc
    (3 * (2 * y + x + (tau ^ 2 + tau - 1))) ^ 2 =
        9 * (-1 / 3 : K) := by rw [mul_pow, hsquare]; ring
    _ = -3 := by norm_num

private theorem cubic_factor_impossible (x : K)
    (hcubic :
      (x + (tau ^ 2 + tau - 3) / 3) ^ 3 +
        (2 / 3) * (x + (tau ^ 2 + tau - 3) / 3) - 2 / 27 = 0) : False := by
  let z : K := 3 * (x + (tau ^ 2 + tau - 3) / 3)
  apply depressedPolynomial_no_root z
  rw [show depressedPolynomial.map (algebraMap ℚ K) =
    X ^ 3 + 6 * X - 2 by norm_num [depressedPolynomial]]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  dsimp only [z]
  linear_combination 27 * hcubic

theorem eq_zero_of_three_nsmul_eq_zero
    (P : quotientCurve.toAffine.Point) (hP : (3 : ℕ) • P = 0) :
    P = 0 := by
  cases P with
  | zero => rfl
  | some x y hxy =>
      exfalso
      have hpsi := eval_psi_three_eq_zero_of_three_nsmul hxy hP
      rw [quotientCurve_psi_three_factorization] at hpsi
      rcases mul_eq_zero.mp hpsi with hlinear | hcubic
      · exact linear_factor_impossible hxy hlinear
      · exact cubic_factor_impossible x hcubic

end

end MazurTorsion.XOneEighteenQuotientThreeTorsion
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D77 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D41 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionArithmetic.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module
open scoped Matrix

namespace MazurTorsion.XOneEighteenTwoDivisionArithmetic

noncomputable section

namespace Q

abbrev K := MazurTorsion.XOneEighteenRealCubicQuotient.K
abbrev tau := MazurTorsion.XOneEighteenRealCubicQuotient.tau
abbrev cubicPolynomial :=
  MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial
theorem cubicPolynomial_irreducible : Irreducible cubicPolynomial :=
  MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial_irreducible
theorem tau_cubic : tau ^ 3 = 3 * tau + 1 :=
  MazurTorsion.XOneEighteenRealCubicQuotient.tau_cubic

end Q

theorem coefficientPolynomial_discriminant :
    Q.cubicPolynomial.discr = 81 := by
  rw [Polynomial.discr_of_degree_eq_three]
  · norm_num [Q.cubicPolynomial,
      MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial,
      coeff_sub, coeff_add, coeff_mul,
      coeff_X_pow, coeff_X, coeff_one]
  · have hdegree : Q.cubicPolynomial.natDegree = 3 := by
      simp only [Q.cubicPolynomial,
        MazurTorsion.XOneEighteenRealCubicQuotient.cubicPolynomial]
      compute_degree!
    rw [degree_eq_natDegree Q.cubicPolynomial_irreducible.ne_zero, hdegree]
    norm_num

private def twoDivisionPolynomialInt : Polynomial ℤ :=
  X ^ 3 - 3 * X - 10

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private theorem twoDivisionPolynomialInt_monic :
    twoDivisionPolynomialInt.Monic := by
  simp only [twoDivisionPolynomialInt]
  monicity <;> norm_num

private theorem twoDivisionPolynomialInt_mod_eleven :
    twoDivisionPolynomialInt.map (Int.castRingHom (ZMod 11)) =
      (X ^ 3 + 8 * X + 1 : Polynomial (ZMod 11)) := by
  norm_num [twoDivisionPolynomialInt]
  have hthree : (3 : ZMod 11) = -8 := by decide
  have hten : (10 : ZMod 11) = -1 := by decide
  rw [← Polynomial.C_ofNat 3, ← Polynomial.C_ofNat 10,
    ← Polynomial.C_ofNat 8, ← Polynomial.C_1]
  rw [hthree, hten]
  simp only [map_neg]
  ring

private theorem twoDivisionPolynomial_mod_eleven_irreducible :
    Irreducible (X ^ 3 + 8 * X + 1 : Polynomial (ZMod 11)) := by
  have hdegree :
      (X ^ 3 + 8 * X + 1 : Polynomial (ZMod 11)).natDegree = 3 := by
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (p := (X ^ 3 + 8 * X + 1 : Polynomial (ZMod 11))) ?_ ?_
  · rw [hdegree]
    norm_num
  · intro z
    unfold Polynomial.IsRoot
    rw [eval_add, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat, eval_X,
      eval_one]
    fin_cases z <;> decide

private theorem twoDivisionPolynomialInt_irreducible :
    Irreducible twoDivisionPolynomialInt := by
  apply twoDivisionPolynomialInt_monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 11))
  simpa only [twoDivisionPolynomialInt_mod_eleven] using
    twoDivisionPolynomial_mod_eleven_irreducible

def twoDivisionPolynomial : Polynomial ℚ :=
  X ^ 3 - 3 * X - 10

private theorem twoDivisionPolynomial_eq_map_int :
    twoDivisionPolynomialInt.map (algebraMap ℤ ℚ) =
      twoDivisionPolynomial := by
  norm_num [twoDivisionPolynomialInt, twoDivisionPolynomial]

theorem twoDivisionPolynomial_irreducible :
    Irreducible twoDivisionPolynomial := by
  rw [← twoDivisionPolynomial_eq_map_int]
  exact
    (twoDivisionPolynomialInt_monic.irreducible_iff_irreducible_map_fraction_map
      (K := ℚ)).mp twoDivisionPolynomialInt_irreducible

instance twoDivisionPolynomial_irreducibleFact :
    Fact (Irreducible twoDivisionPolynomial) :=
  ⟨twoDivisionPolynomial_irreducible⟩

theorem twoDivisionPolynomial_natDegree :
    twoDivisionPolynomial.natDegree = 3 := by
  simp only [twoDivisionPolynomial]
  compute_degree!

theorem twoDivisionPolynomial_discriminant :
    twoDivisionPolynomial.discr = -2592 := by
  rw [Polynomial.discr_of_degree_eq_three]
  · norm_num [twoDivisionPolynomial, coeff_sub, coeff_add, coeff_mul,
      coeff_X_pow, coeff_X, coeff_one]
  · rw [degree_eq_natDegree (twoDivisionPolynomial_irreducible.ne_zero),
      twoDivisionPolynomial_natDegree]
    norm_num

abbrev F := AdjoinRoot twoDivisionPolynomial

def sigma : F :=
  AdjoinRoot.root twoDivisionPolynomial

theorem sigma_cubic : sigma ^ 3 = 3 * sigma + 10 := by
  have h : AdjoinRoot.mk twoDivisionPolynomial twoDivisionPolynomial = 0 :=
    AdjoinRoot.mk_self
  change AdjoinRoot.mk twoDivisionPolynomial
    (X ^ 3 - 3 * X - 10 : Polynomial ℚ) = 0 at h
  rw [map_sub, map_sub, map_pow, map_mul, map_ofNat, map_ofNat,
    AdjoinRoot.mk_X] at h
  have h' : sigma ^ 3 - 3 * sigma - 10 = 0 := by
    simpa only [sigma] using h
  linear_combination h'

theorem finrank_F_over_rat : Module.finrank ℚ F = 3 := by
  rw [AdjoinRoot.finrank_eq_natDegree
    (twoDivisionPolynomial_irreducible.ne_zero),
    twoDivisionPolynomial_natDegree]

def twoDivisionZ : F :=
  3 * sigma ^ 2 - 6 * sigma - 5

theorem twoDivisionZ_cubic :
    twoDivisionZ ^ 3 - 3 * twoDivisionZ ^ 2 +
        408 * twoDivisionZ + 80 = 0 := by
  simp only [twoDivisionZ]
  linear_combination
    (27 * sigma ^ 3 - 162 * sigma ^ 2 + 243 * sigma + 216) *
      (sigma_cubic)

theorem twoDivisionX_cubic :
    4 * (twoDivisionZ / 4) ^ 3 - 3 * (twoDivisionZ / 4) ^ 2 +
        102 * (twoDivisionZ / 4) + 5 = 0 := by
  linear_combination (1 / 16 : F) * twoDivisionZ_cubic

def relativePolynomial : Polynomial Q.K :=
  X ^ 3 - 3 * X - 10

theorem relativePolynomial_monic : relativePolynomial.Monic := by
  simp only [relativePolynomial]
  monicity <;> norm_num

theorem relativePolynomial_natDegree : relativePolynomial.natDegree = 3 := by
  simp only [relativePolynomial]
  compute_degree!

theorem relativePolynomial_discriminant :
    relativePolynomial.discr = -2592 := by
  rw [Polynomial.discr_of_degree_eq_three]
  · norm_num [relativePolynomial, coeff_sub, coeff_add, coeff_mul,
      coeff_X_pow, coeff_X, coeff_one]
  · rw [degree_eq_natDegree relativePolynomial_monic.ne_zero,
      relativePolynomial_natDegree]
    norm_num

abbrev M := AdjoinRoot relativePolynomial

def s : M :=
  AdjoinRoot.root relativePolynomial

def t : M :=
  algebraMap Q.K M Q.tau

theorem t_cubic : t ^ 3 = 3 * t + 1 := by
  simpa only [t, map_pow, map_mul, map_ofNat, map_add, map_one] using
    congrArg (algebraMap Q.K M) Q.tau_cubic

theorem s_cubic : s ^ 3 = 3 * s + 10 := by
  have h : AdjoinRoot.mk relativePolynomial relativePolynomial = 0 :=
    AdjoinRoot.mk_self
  change AdjoinRoot.mk relativePolynomial
    (X ^ 3 - 3 * X - 10 : Polynomial Q.K) = 0 at h
  rw [map_sub, map_sub, map_pow, map_mul, map_ofNat, map_ofNat,
    AdjoinRoot.mk_X] at h
  have h' : s ^ 3 - 3 * s - 10 = 0 := by
    simpa only [s] using h
  linear_combination h'

theorem finrank_M_over_K : Module.finrank Q.K M = 3 := by
  rw [(AdjoinRoot.powerBasis' relativePolynomial_monic).finrank]
  exact relativePolynomial_natDegree

def relativeTwoDivisionZ : M :=
  3 * s ^ 2 - 6 * s - 5

theorem relativeTwoDivisionZ_cubic :
    relativeTwoDivisionZ ^ 3 - 3 * relativeTwoDivisionZ ^ 2 +
        408 * relativeTwoDivisionZ + 80 = 0 := by
  simp only [relativeTwoDivisionZ]
  linear_combination
    (27 * s ^ 3 - 162 * s ^ 2 + 243 * s + 216) * s_cubic

def quadraticElement (a b c : Q.K) : M :=
  AdjoinRoot.mk relativePolynomial
    (C a * X ^ 2 + C b * X + C c)

theorem quadraticElement_eq (a b c : Q.K) :
    quadraticElement a b c =
      algebraMap Q.K M a * s ^ 2 + algebraMap Q.K M b * s +
        algebraMap Q.K M c := by
  simp [quadraticElement, s]

def relativeBasis : Basis (Fin 3) Q.K M :=
  (AdjoinRoot.powerBasis' relativePolynomial_monic).basis.reindex
    (finCongr relativePolynomial_natDegree)

private theorem s_pow_four : s ^ 4 = 3 * s ^ 2 + 10 * s := by
  calc
    s ^ 4 = s * s ^ 3 := by ring
    _ = s * (3 * s + 10) := by rw [s_cubic]
    _ = 3 * s ^ 2 + 10 * s := by ring

theorem norm_quadraticElement (a b c : Q.K) :
    Algebra.norm Q.K (quadraticElement a b c) =
      100 * a ^ 3 - 30 * a ^ 2 * b + 9 * a ^ 2 * c -
        30 * a * b * c + 6 * a * c ^ 2 + 10 * b ^ 3 -
        3 * b ^ 2 * c + c ^ 3 := by
  let pb := AdjoinRoot.powerBasis' relativePolynomial_monic
  rw [quadraticElement_eq, Algebra.norm_eq_matrix_det pb.basis]
  simp only [map_add, map_mul, map_pow]
  rw [(Algebra.leftMulMatrix pb.basis).commutes a,
    (Algebra.leftMulMatrix pb.basis).commutes b,
    (Algebra.leftMulMatrix pb.basis).commutes c]
  have hs : s = pb.gen := rfl
  rw [hs, pb.leftMulMatrix]
  have hmin : pb.minpolyGen = relativePolynomial := by
    dsimp [pb]
    rw [PowerBasis.minpolyGen_eq,
      AdjoinRoot.powerBasis'_gen,
      AdjoinRoot.minpoly_root relativePolynomial_monic.ne_zero,
      relativePolynomial_monic.leadingCoeff, inv_one, C_1, mul_one]
  rw [hmin]
  have hdim : pb.dim = 3 := relativePolynomial_natDegree
  let e : Fin pb.dim ≃ Fin 3 := finCongr hdim
  let companion : Matrix (Fin pb.dim) (Fin pb.dim) Q.K :=
    fun i j ↦ if (j : ℕ) + 1 = pb.dim then
      -relativePolynomial.coeff i
    else if (i : ℕ) = j + 1 then 1 else 0
  change Matrix.det
    (algebraMap Q.K (Matrix (Fin pb.dim) (Fin pb.dim) Q.K) a *
          companion ^ 2 +
        algebraMap Q.K (Matrix (Fin pb.dim) (Fin pb.dim) Q.K) b *
          companion +
      algebraMap Q.K (Matrix (Fin pb.dim) (Fin pb.dim) Q.K) c) = _
  have hcompanion :
      Matrix.reindexAlgEquiv Q.K Q.K e companion =
        !![0, 0, 10; 1, 0, 3; 0, 1, 0] := by
    ext i j
    change companion (e.symm i) (e.symm j) = _
    fin_cases i <;> fin_cases j <;>
      simp [companion, e, hdim, relativePolynomial, coeff_sub,
        coeff_X_pow, coeff_X]
  conv_lhs => rw [← Matrix.det_reindexAlgEquiv Q.K (R := Q.K) e]
  rw [map_add, map_add, map_mul, map_pow, map_mul]
  rw [(Matrix.reindexAlgEquiv Q.K Q.K e).commutes a,
    (Matrix.reindexAlgEquiv Q.K Q.K e).commutes b,
    (Matrix.reindexAlgEquiv Q.K Q.K e).commutes c]
  rw [hcompanion]
  rw [Matrix.det_fin_three]
  simp [Matrix.algebraMap_matrix_apply, Matrix.mul_apply, pow_two]
  ring

def alpha : M :=
  quadraticElement
    ((2 * Q.tau ^ 2 - Q.tau - 1) / 18)
    ((-4 * Q.tau ^ 2 - Q.tau + 11) / 18)
    ((-4 * Q.tau ^ 2 + 2 * Q.tau + 14) / 18)

def beta : M :=
  quadraticElement
    ((-Q.tau ^ 2 + 2 * Q.tau + 2) / 18)
    ((-Q.tau ^ 2 + 2 * Q.tau + 8) / 18)
    ((8 * Q.tau ^ 2 + 8 * Q.tau - 10) / 18)

def rho : M :=
  quadraticElement (-Q.tau / 6) ((Q.tau - 2) / 6)
    ((2 * Q.tau ^ 2 + 2 * Q.tau - 8) / 6)

def h1 : M :=
  quadraticElement
    ((-Q.tau ^ 2 + 2 * Q.tau + 2) / 18)
    ((-Q.tau ^ 2 + 2 * Q.tau + 8) / 18)
    ((4 * Q.tau ^ 2 - 5 * Q.tau - 5) / 9)

def h2 : M :=
  quadraticElement (1 / 6) (1 / 6)
    ((Q.tau ^ 2 + Q.tau) / 3 - 1)

def h3 : M :=
  quadraticElement
    ((2 * Q.tau ^ 2 - Q.tau + 2) / 18)
    ((2 * Q.tau ^ 2 - 7 * Q.tau + 14) / 18)
    ((4 * Q.tau ^ 2 - 5 * Q.tau + 4) / 9)

def h4 : M :=
  quadraticElement ((-Q.tau ^ 2 + 3) / 6)
    ((Q.tau ^ 2 + 1) / 6) (Q.tau ^ 2 - 5 / 3)

end

end MazurTorsion.XOneEighteenTwoDivisionArithmetic
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D41 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.X42 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/OrderThirtyFiveRankBoundary.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve

namespace MazurTorsion.OrderThirtyFive

open WeierstrassCurve.Affine

def normalizedThreeRange : AddSubgroup threeTorsionCurve.toAffine.Point :=
  (nsmulAddMonoidHom
    (α := threeTorsionCurve.toAffine.Point) 3).range

theorem mem_normalizedThreeRange_iff_exists_candidateComposite
    (P : threeTorsionCurve.toAffine.Point) :
    P ∈ normalizedThreeRange ↔
      ∃ Q : threeTorsionCurve.toAffine.Point,
        P = veluThreeDualCandidatePointFun
          (veluThreeCandidatePointFun Q) := by
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [veluThreeDualCandidatePointFun_candidate]
    exact hQ.symm
  · rintro ⟨Q, rfl⟩
    refine ⟨Q, ?_⟩
    exact (veluThreeDualCandidatePointFun_candidate Q).symm

def normalizedThreeRepresentative (i : Fin 3) :
    threeTorsionCurve.toAffine.Point :=
  i.val • threeTorsionOrigin

def ThreeCosetBound : Prop :=
  ∀ P : threeTorsionCurve.toAffine.Point,
    ∃ i : Fin 3, ∃ Q : threeTorsionCurve.toAffine.Point,
      P = normalizedThreeRepresentative i + (3 : ℕ) • Q

def optimalQuotientModelThreeRange :
    AddSubgroup optimalQuotientModel.toAffine.Point :=
  (nsmulAddMonoidHom
    (α := optimalQuotientModel.toAffine.Point) 3).range

def optimalQuotientModelThreeRepresentative (i : Fin 3) :
    optimalQuotientModel.toAffine.Point :=
  i.val • modelThreeTorsion

private theorem optimalQuotientModel_cosets_of_normalized
    (hcosets : ThreeCosetBound) :
    ∀ P : optimalQuotientModel.toAffine.Point,
      ∃ i : Fin 3, ∃ Q : optimalQuotientModel.toAffine.Point,
        P = optimalQuotientModelThreeRepresentative i + (3 : ℕ) • Q := by
  intro P
  obtain ⟨i, Q, hQ⟩ := hcosets (threeTorsionEquiv.symm P)
  refine ⟨i, threeTorsionEquiv Q, ?_⟩
  calc
    P = threeTorsionEquiv (threeTorsionEquiv.symm P) := by
      rw [threeTorsionEquiv.apply_symm_apply]
    _ = threeTorsionEquiv
          (normalizedThreeRepresentative i + (3 : ℕ) • Q) := by
      rw [hQ]
    _ = optimalQuotientModelThreeRepresentative i +
          (3 : ℕ) • threeTorsionEquiv Q := by
      simp only [map_add, map_nsmul, normalizedThreeRepresentative,
        optimalQuotientModelThreeRepresentative,
        threeTorsionEquiv_origin]

theorem optimalQuotientModel_three_quotient_surjective
    (hcosets : ThreeCosetBound) :
    Function.Surjective
      (fun i : Fin 3 ↦
        QuotientAddGroup.mk' optimalQuotientModelThreeRange
          (optimalQuotientModelThreeRepresentative i)) := by
  intro c
  obtain ⟨P, rfl⟩ :=
    QuotientAddGroup.mk'_surjective optimalQuotientModelThreeRange c
  obtain ⟨i, Q, hP⟩ :=
    optimalQuotientModel_cosets_of_normalized hcosets P
  refine ⟨i, (QuotientAddGroup.mk'_eq_mk'
    optimalQuotientModelThreeRange).mpr ?_⟩
  refine ⟨(3 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
  exact hP.symm

theorem optimalQuotientModel_three_finiteIndex_of_cosetBound
    (hcosets : ThreeCosetBound) :
    optimalQuotientModelThreeRange.FiniteIndex := by
  letI : Finite
      (optimalQuotientModel.toAffine.Point ⧸
        optimalQuotientModelThreeRange) :=
    Finite.of_surjective _
      (optimalQuotientModel_three_quotient_surjective hcosets)
  exact AddSubgroup.finiteIndex_of_finite_quotient

theorem optimalQuotientModel_point_fg_of_cosetBound
    (hcosets : ThreeCosetBound) :
    AddGroup.FG optimalQuotientModel.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_finiteIndex_three
    optimalQuotientModel
    (optimalQuotientModel_three_finiteIndex_of_cosetBound hcosets)

theorem optimalQuotientModel_three_index_le_three_of_cosetBound
    (hcosets : ThreeCosetBound) :
    optimalQuotientModelThreeRange.index ≤ 3 := by
  letI : Finite
      (optimalQuotientModel.toAffine.Point ⧸
        optimalQuotientModelThreeRange) :=
    Finite.of_surjective _
      (optimalQuotientModel_three_quotient_surjective hcosets)
  rw [AddSubgroup.index_eq_card]
  exact
    (Nat.card_le_card_of_surjective _
      (optimalQuotientModel_three_quotient_surjective hcosets)).trans_eq
        (by simp)

private theorem optimalQuotientModel_three_nsmul_of_torsion
    (P : AddCommGroup.torsion optimalQuotientModel.toAffine.Point) :
    (3 : ℕ) • (P : optimalQuotientModel.toAffine.Point) = 0 := by
  obtain ⟨z, rfl⟩ := optimalQuotientModelTorsionEquiv.surjective P
  change
    (((3 : ℕ) •
        (optimalQuotientModelTorsionEquiv z :
          AddCommGroup.torsion optimalQuotientModel.toAffine.Point) :
      AddCommGroup.torsion optimalQuotientModel.toAffine.Point) :
        optimalQuotientModel.toAffine.Point) = 0
  rw [← map_nsmul]
  have hz : (3 : ℕ) • z = 0 := by
    calc
      (3 : ℕ) • z = (3 : ZMod 3) • z :=
        (Nat.cast_smul_eq_nsmul (ZMod 3) 3 z).symm
      _ = 0 := by
        rw [show (3 : ZMod 3) = 0 by decide, zero_smul]
  rw [hz, map_zero]
  rfl

noncomputable def optimalQuotientModelTorsionEquivThreeKernel :
    AddCommGroup.torsion optimalQuotientModel.toAffine.Point ≃+
      (nsmulAddMonoidHom
        (α := optimalQuotientModel.toAffine.Point) 3).ker where
  toFun P := ⟨P, optimalQuotientModel_three_nsmul_of_torsion P⟩
  invFun P :=
    ⟨P, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨3, by norm_num, P.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem optimalQuotientModel_threeKernel_card :
    Nat.card
      (nsmulAddMonoidHom
        (α := optimalQuotientModel.toAffine.Point) 3).ker = 3 := by
  rw [← Nat.card_congr
    optimalQuotientModelTorsionEquivThreeKernel.toEquiv]
  exact optimalQuotientModel_torsion_card_eq_three

theorem optimalQuotientModel_point_rank_zero_of_cosetBound
    (hcosets : ThreeCosetBound) :
    Module.finrank ℤ optimalQuotientModel.toAffine.Point = 0 := by
  letI : AddGroup.FG optimalQuotientModel.toAffine.Point :=
    optimalQuotientModel_point_fg_of_cosetBound hcosets
  have hformula :=
    AddSubgroup.index_range_nsmul_of_fg
      optimalQuotientModel.toAffine.Point
      (by norm_num : (3 : ℕ) ≠ 0)
  change
    optimalQuotientModelThreeRange.index =
      3 ^ Module.finrank ℤ optimalQuotientModel.toAffine.Point *
        Nat.card
          (nsmulAddMonoidHom
            (α := optimalQuotientModel.toAffine.Point) 3).ker at hformula
  rw [optimalQuotientModel_threeKernel_card] at hformula
  have hindex : optimalQuotientModelThreeRange.index ≤ 3 :=
    optimalQuotientModel_three_index_le_three_of_cosetBound hcosets
  have hpow :
      3 ^ Module.finrank ℤ optimalQuotientModel.toAffine.Point ≤ 1 := by
    omega
  have hpowequal :
      3 ^ Module.finrank ℤ optimalQuotientModel.toAffine.Point = 1 :=
    le_antisymm hpow (Nat.one_le_pow _ _ (by norm_num))
  simpa using hpowequal

theorem optimalQuotientModel_point_finite_of_cosetBound
    (hcosets : ThreeCosetBound) :
    Finite optimalQuotientModel.toAffine.Point := by
  letI : AddGroup.FG optimalQuotientModel.toAffine.Point :=
    optimalQuotientModel_point_fg_of_cosetBound hcosets
  letI : Module.Finite ℤ optimalQuotientModel.toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr
      (optimalQuotientModel_point_fg_of_cosetBound hcosets)
  have hmoduleTorsion :
      Module.IsTorsion ℤ optimalQuotientModel.toAffine.Point :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ)).mp
      (optimalQuotientModel_point_rank_zero_of_cosetBound hcosets)
  exact
    AddCommGroup.finite_of_fg_torsion
      optimalQuotientModel.toAffine.Point
      (AddMonoid.isTorsion_iff_isTorsion_int.mpr hmoduleTorsion)

end MazurTorsion.OrderThirtyFive
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.X42 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D83 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenQuotientMod17.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open WeierstrassCurve

namespace MazurTorsion.XOneEighteenQuotientMod17

open WeierstrassCurve.Affine
  IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum
open MazurTorsion.XOneEighteenRealCubicQuotient

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def integralRationalModel : WeierstrassCurve ℤ :=
  ⟨1, -1, 1, 25, 1⟩

theorem integralRationalModel_map_K :
    integralRationalModel.map (algebraMap ℤ K) = rationalModel := by
  ext <;> simp [integralRationalModel, rationalModel]

theorem integralRationalModel_discriminant :
    integralRationalModel.Δ = -1062882 := by
  norm_num [integralRationalModel, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

def intPrimeSeventeen : HeightOneSpectrum ℤ :=
  .ofPrime (p := Ideal.span {(17 : ℤ)})
    (Ideal.prime_span_singleton_iff.mpr
      (Nat.prime_iff_prime_int.mp (by decide)))

@[simp] theorem intPrimeSeventeen_asIdeal :
    intPrimeSeventeen.asIdeal = Ideal.span {(17 : ℤ)} :=
  rfl

noncomputable instance :
    DecidableEq (ℤ ⧸ intPrimeSeventeen.asIdeal) :=
  (Int.quotientSpanNatEquivZMod 17).toEquiv.decidableEq

instance integralRationalModel_red_isElliptic :
    (redCurve intPrimeSeventeen integralRationalModel).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  change
    (integralRationalModel.map
      (algebraMap ℤ (ℤ ⧸ intPrimeSeventeen.asIdeal))).Δ ≠ 0
  rw [Ne, WeierstrassCurve.map_Δ,
    Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem,
    intPrimeSeventeen_asIdeal,
    Ideal.mem_span_singleton]
  norm_num [integralRationalModel_discriminant]

def rationalModelModSeventeen : WeierstrassCurve (ZMod 17) :=
  ⟨1, -1, 1, 25, 1⟩

instance rationalModelModSeventeen_isElliptic :
    rationalModelModSeventeen.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  decide

noncomputable def residueSeventeenAlgEquiv :
    (ℤ ⧸ intPrimeSeventeen.asIdeal) ≃ₐ[ℤ] ZMod 17 :=
  AlgEquiv.ofRingEquiv
    (f := Int.quotientSpanNatEquivZMod 17) fun x ↦ by
      change (Int.quotientSpanNatEquivZMod 17 :
        (ℤ ⧸ Ideal.span {((17 : ℕ) : ℤ)}) →+* ZMod 17)
          (Ideal.Quotient.mk (Ideal.span {((17 : ℕ) : ℤ)}) x) =
            Int.castRingHom (ZMod 17) x
      simpa only [RingHom.comp_apply] using DFunLike.congr_fun
        (Int.quotientSpanNatEquivZMod_comp_Quotient_mk 17) x

private theorem baseChange_modSeventeen :
    ((integralRationalModel.toAffine ⁄ (ZMod 17)) :
      WeierstrassCurve _).toAffine =
        rationalModelModSeventeen.toAffine := by
  ext <;> decide +kernel

noncomputable def reducedPointEquiv :
    (redCurve intPrimeSeventeen integralRationalModel).Point ≃+
      rationalModelModSeventeen.toAffine.Point :=
  (Point.mapEquiv (W' := integralRationalModel.toAffine)
      residueSeventeenAlgEquiv).trans
    (Point.congr baseChange_modSeventeen)

noncomputable instance reducedPoint_finite :
    Finite (redCurve intPrimeSeventeen integralRationalModel).Point :=
  .of_equiv rationalModelModSeventeen.toAffine.Point
    reducedPointEquiv.symm.toEquiv

theorem card_reducedCurve_seventeen :
    Nat.card (redCurve intPrimeSeventeen integralRationalModel).Point = 21 := by
  calc
    Nat.card (redCurve intPrimeSeventeen integralRationalModel).Point =
        Fintype.card rationalModelModSeventeen.toAffine.Point :=
      (Nat.card_congr reducedPointEquiv.toEquiv).trans
        Nat.card_eq_fintype_card
    _ = 21 := by decide

theorem card_rationalModelModSeventeen :
    Fintype.card rationalModelModSeventeen.toAffine.Point = 21 := by
  decide

theorem reducedPoint_addOrderOf_dvd_twentyOne
    (P : (redCurve intPrimeSeventeen integralRationalModel).Point) :
    addOrderOf P ∣ 21 := by
  rw [← card_reducedCurve_seventeen]
  exact addOrderOf_dvd_natCard P

theorem addOrderOf_dvd_twentyOne
    (P : rationalModelModSeventeen.toAffine.Point) :
    addOrderOf P ∣ 21 := by
  simpa [card_rationalModelModSeventeen] using addOrderOf_dvd_natCard P

end MazurTorsion.XOneEighteenQuotientMod17
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D83 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.NEval1 === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/Kubert/OrderSevenIsogenyDoublingCertificateEval1.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

namespace MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal

private lemma eval_4 (d : ℚ) : EvalCertificate d 4 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_5 (d : ℚ) : EvalCertificate d 5 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_6 (d : ℚ) : EvalCertificate d 6 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

private lemma eval_7 (d : ℚ) : EvalCertificate d 7 := by
  simp [EvalCertificate, veluXHomogeneousPolynomial,
    sourceDoubleXPolynomial, sourceCompletedCubicPolynomial,
    doubleXHomogeneousPolynomial, veluXPolynomial, kernelPolynomial,
    orderSevenVeluXNumerator, orderSevenKernelPolynomial,
    orderSevenFamily, orderSevenQuotient, orderSevenB, orderSevenC,
    tateNormalCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;>
  ring

theorem evalBlock1 (d : ℚ) (i : Fin 4) :
    EvalCertificate d ((i : ℚ) + 4) := by
  fin_cases i
  · (convert eval_4 d using 1; norm_num)
  · (convert eval_5 d using 1; norm_num)
  · (convert eval_6 d using 1; norm_num)
  · (convert eval_7 d using 1; norm_num)

end MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.NEval1 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurCompositeExclusions === -/
section
theorem Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzCompositeExclusions : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P ∉ ([14, 15, 16, 20, 21, 24, 27] : List ℕ)) := by
  classical
  intro E _ P hmem
  have hE : E.map (algebraMap ℚ ℚ) = E := by
    rw [Algebra.algebraMap_self, WeierstrassCurve.map_id]
  let e : E.toAffine.Point ≃+ (E.map (algebraMap ℚ ℚ)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.equivOfEq hE.symm
  let Q : (E.map (algebraMap ℚ ℚ)).toAffine.Point := e P
  have hord : addOrderOf Q = addOrderOf P :=
    addOrderOf_injective e.toAddMonoidHom e.injective P
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_fourteen E Q (hord.trans h)
  · exact MazurTorsion.Kubert.no_rational_point_of_order_fifteen E Q (hord.trans h)
  · exact MazurTorsion.Kubert.no_rational_point_of_order_sixteen E P h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_twenty E P h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_twentyOne E P h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_twenty_four E P h
  · exact MazurTorsion.Kubert.no_rational_point_of_order_twentySeven E P h
end

/- === END Conjectures.CenterManuscripts.MazurCompositeExclusions === -/
