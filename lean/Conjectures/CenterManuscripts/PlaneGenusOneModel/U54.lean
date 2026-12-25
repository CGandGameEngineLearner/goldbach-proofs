import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U16
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U53

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB25.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D59 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionTriadicLift.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module NumberField

namespace MazurTorsion.XOneEighteenTwoDivisionTriadicLift

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionPrimitive
open MazurTorsion.XOneEighteenTwoDivisionSmallDiscriminant
open MazurTorsion.XOneEighteenTwoDivisionIntegralModel
open MazurTorsion.XOneEighteenTwoDivisionIntegralElements
open MazurTorsion.XOneEighteenTwoDivisionSmallPrimes
open MazurTorsion.XOneEighteenTwoDivisionPrincipalSmallPrimes
open MazurTorsion.XOneEighteenTwoDivisionTriadicPrime
open NumberField Ideal RingOfIntegers UniqueFactorizationMonoid

def normalizedRelativePolynomial : Polynomial Q.K :=
  X ^ 3 + C (Q.tau ^ 2 - 3) * X ^ 2 +
    C (-2 * Q.tau ^ 2 + Q.tau + 4) * X - 1

theorem normalizedRelativePolynomial_monic :
    normalizedRelativePolynomial.Monic := by
  simp only [normalizedRelativePolynomial]
  monicity <;> norm_num

theorem normalizedRelativePolynomial_natDegree :
    normalizedRelativePolynomial.natDegree = 3 := by
  simp only [normalizedRelativePolynomial]
  compute_degree!

private def normalizedRelativeExpression : Polynomial ℚ :=
  X ^ 3 + (coefficientPolynomial ^ 2 - 3) * X ^ 2 +
    (-2 * coefficientPolynomial ^ 2 + coefficientPolynomial + 4) * X - 1

private def normalizedRelativeReductionQuotient : Polynomial ℚ :=
  X ^ 9 - 7 * X ^ 8 + 21 * X ^ 7 - 36 * X ^ 6 +
    39 * X ^ 5 - 28 * X ^ 4 + 13 * X ^ 3 -
    2 * X ^ 2 - X + 1

private theorem normalizedRelative_reduction_identity :
    normalizedRelativeExpression =
      normalizedRelativeReductionQuotient * normalizedPolynomial := by
  simp only [normalizedRelativeExpression,
    normalizedRelativeReductionQuotient, coefficientPolynomial,
    normalizedPolynomial]
  ring

private theorem normalizedRelativeExpression_root :
    Polynomial.aeval normalizedElement normalizedRelativeExpression = 0 := by
  rw [normalizedRelative_reduction_identity]
  simp only [map_mul, normalizedElement_root, mul_zero]

theorem normalizedElement_relative_root :
    Polynomial.aeval normalizedElement normalizedRelativePolynomial = 0 := by
  simp only [normalizedRelativePolynomial, map_sub, map_add, map_mul,
    map_pow, aeval_X, aeval_C, map_neg, map_one, map_ofNat]
  change normalizedElement ^ 3 +
      (t ^ 2 - 3) * normalizedElement ^ 2 +
      (-2 * t ^ 2 + t + 4) * normalizedElement - 1 = 0
  rw [coefficientGenerator_formula]
  simpa only [normalizedRelativeExpression, map_sub, map_add, map_mul,
    map_pow, map_ofNat, map_neg, map_one, aeval_X] using
    normalizedRelativeExpression_root

theorem normalizedElement_adjoin_coefficient_eq_top :
    Algebra.adjoin Q.K ({normalizedElement} : Set M) = ⊤ := by
  apply top_unique
  intro z hz
  have hzRat : z ∈ Algebra.adjoin ℚ ({normalizedElement} : Set M) := by
    rw [normalizedElement_adjoin_eq_top]
    trivial
  have hle : Algebra.adjoin ℚ ({normalizedElement} : Set M) ≤
      (Algebra.adjoin Q.K ({normalizedElement} : Set M)).restrictScalars ℚ := by
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Algebra.subset_adjoin (R := Q.K) (Set.mem_singleton normalizedElement)
  exact hle hzRat

private def normalizedRelativePowerBasis : PowerBasis Q.K M :=
  PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite Q.K normalizedElement)
    normalizedElement_adjoin_coefficient_eq_top

@[simp]
private theorem normalizedRelativePowerBasis_gen :
    normalizedRelativePowerBasis.gen = normalizedElement := by
  rw [normalizedRelativePowerBasis, PowerBasis.ofAdjoinEqTop_gen]

private theorem normalizedElement_relative_minpoly_natDegree :
    (minpoly Q.K normalizedElement).natDegree = 3 := by
  calc
    (minpoly Q.K normalizedElement).natDegree =
        normalizedRelativePowerBasis.dim := by
      simpa only [normalizedRelativePowerBasis_gen] using
        normalizedRelativePowerBasis.natDegree_minpoly
    _ = Module.finrank Q.K M := normalizedRelativePowerBasis.finrank.symm
    _ = 3 := finrank_M_over_K

theorem normalizedElement_minpoly_relative :
    minpoly Q.K normalizedElement = normalizedRelativePolynomial := by
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegral.of_finite Q.K normalizedElement))
    normalizedRelativePolynomial_monic
    (minpoly.dvd Q.K normalizedElement normalizedElement_relative_root)
    (by rw [normalizedRelativePolynomial_natDegree,
      normalizedElement_relative_minpoly_natDegree])).symm

theorem normalizedRelativePolynomial_irreducible :
    Irreducible normalizedRelativePolynomial := by
  rw [← normalizedElement_minpoly_relative]
  exact minpoly.irreducible (IsIntegral.of_finite Q.K normalizedElement)

private instance normalizedRelativePolynomial_irreducibleFact :
    Fact (Irreducible normalizedRelativePolynomial) :=
  ⟨normalizedRelativePolynomial_irreducible⟩

theorem normalizedRelativePolynomial_discriminant :
    normalizedRelativePolynomial.discr = -8 := by
  have hcoeffZero : normalizedRelativePolynomial.coeff 0 = -1 := by
    simp only [normalizedRelativePolynomial, coeff_sub, coeff_add,
      coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_one]
    norm_num
  have hcoeffOne : normalizedRelativePolynomial.coeff 1 =
      -2 * Q.tau ^ 2 + Q.tau + 4 := by
    simp only [normalizedRelativePolynomial, coeff_sub, coeff_add,
      coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_one]
    norm_num
  have hcoeffTwo : normalizedRelativePolynomial.coeff 2 =
      Q.tau ^ 2 - 3 := by
    simp only [normalizedRelativePolynomial, coeff_sub, coeff_add,
      coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_one]
    norm_num
  have hcoeffThree : normalizedRelativePolynomial.coeff 3 = 1 := by
    simp only [normalizedRelativePolynomial, coeff_sub, coeff_add,
      coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_one]
    norm_num
  rw [Polynomial.discr_of_degree_eq_three]
  · rw [hcoeffZero, hcoeffOne, hcoeffTwo, hcoeffThree]
    ring_nf
    linear_combination
      (4 * Q.tau ^ 5 - 4 * Q.tau ^ 4 + 9 * Q.tau ^ 3 -
        24 * Q.tau ^ 2 - 3 * Q.tau + 23) * Q.tau_cubic
  · rw [degree_eq_natDegree normalizedRelativePolynomial_monic.ne_zero,
      normalizedRelativePolynomial_natDegree]
    norm_num

private theorem normalizedRelativeRoot_satisfies_minpoly :
    Polynomial.aeval (AdjoinRoot.root normalizedRelativePolynomial)
      (minpoly Q.K normalizedRelativePowerBasis.gen) = 0 := by
  rw [normalizedRelativePowerBasis_gen,
    normalizedElement_minpoly_relative]
  rw [aeval_def, AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.eval₂_root normalizedRelativePolynomial

private theorem normalizedRelativePowerBasis_root :
    Polynomial.aeval normalizedRelativePowerBasis.gen
      normalizedRelativePolynomial = 0 := by
  rw [normalizedRelativePowerBasis_gen]
  exact normalizedElement_relative_root

private def normalizedRelativeAdjoinRootEquiv :
    AdjoinRoot normalizedRelativePolynomial ≃ₐ[Q.K] M :=
  AdjoinRoot.equiv' normalizedRelativePolynomial normalizedRelativePowerBasis
    normalizedRelativeRoot_satisfies_minpoly
    normalizedRelativePowerBasis_root

@[simp]
private theorem normalizedRelativeAdjoinRootEquiv_root :
    normalizedRelativeAdjoinRootEquiv
        (AdjoinRoot.root normalizedRelativePolynomial) =
      normalizedElement := by
  change normalizedRelativeAdjoinRootEquiv.toAlgHom
      (AdjoinRoot.root normalizedRelativePolynomial) = normalizedElement
  rw [normalizedRelativeAdjoinRootEquiv, AdjoinRoot.equiv'_toAlgHom]
  calc
    _ = normalizedRelativePowerBasis.gen :=
      AdjoinRoot.liftAlgHom_root normalizedRelativePolynomial _ _ _
    _ = normalizedElement := normalizedRelativePowerBasis_gen

private def normalizedRelativeRootPowerBasis :
    PowerBasis Q.K (AdjoinRoot normalizedRelativePolynomial) :=
  AdjoinRoot.powerBasis normalizedRelativePolynomial_monic.ne_zero

private theorem normalizedRelativePolynomial_derivative_natDegree :
    normalizedRelativePolynomial.derivative.natDegree =
      normalizedRelativePolynomial.natDegree - 1 := by
  have hderivative : normalizedRelativePolynomial.derivative.natDegree = 2 := by
    simp only [normalizedRelativePolynomial, derivative_add, derivative_sub,
      derivative_mul, derivative_pow, derivative_X, derivative_C,
      zero_mul, mul_one, Nat.cast_ofNat, derivative_one, sub_zero]
    compute_degree!
  rw [hderivative, normalizedRelativePolynomial_natDegree]

private theorem normalizedRelativeRootPowerBasis_discriminant :
    Algebra.discr Q.K normalizedRelativeRootPowerBasis.basis =
      normalizedRelativePolynomial.discr := by
  letI : Module.Finite Q.K (AdjoinRoot normalizedRelativePolynomial) :=
    normalizedRelativePolynomial_monic.finite_adjoinRoot
  letI : Algebra.IsAlgebraic Q.K
      (AdjoinRoot normalizedRelativePolynomial) :=
    ⟨fun x ↦ (IsIntegral.of_finite Q.K x).isAlgebraic⟩
  letI : Algebra.IsSeparable Q.K
      (AdjoinRoot normalizedRelativePolynomial) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact AdjoinRoot.discr_powerBasis_eq_discr
    normalizedRelativePolynomial_monic
    normalizedRelativePolynomial_derivative_natDegree

def normalizedRelativeMappedPowerBasis : PowerBasis Q.K M :=
  normalizedRelativeRootPowerBasis.map normalizedRelativeAdjoinRootEquiv

@[simp]
theorem normalizedRelativeMappedPowerBasis_gen :
    normalizedRelativeMappedPowerBasis.gen = normalizedElement := by
  rw [normalizedRelativeMappedPowerBasis, PowerBasis.map_gen,
    normalizedRelativeRootPowerBasis, AdjoinRoot.powerBasis_gen,
    normalizedRelativeAdjoinRootEquiv_root]

theorem normalizedRelativeMappedPowerBasis_discriminant :
    Algebra.discr Q.K normalizedRelativeMappedPowerBasis.basis = -8 := by
  rw [← normalizedRelativePolynomial_discriminant,
    ← normalizedRelativeRootPowerBasis_discriminant]
  exact (Algebra.discr_eq_discr_of_algEquiv
    normalizedRelativeRootPowerBasis.basis
    normalizedRelativeAdjoinRootEquiv).symm

def normalizedRelativePolynomialInteger :
    Polynomial (NumberField.RingOfIntegers Q.K) :=
  X ^ 3 + C (coefficientInteger ^ 2 - 3) * X ^ 2 +
    C (-2 * coefficientInteger ^ 2 + coefficientInteger + 4) * X - 1

theorem normalizedRelativePolynomialInteger_monic :
    normalizedRelativePolynomialInteger.Monic := by
  simp only [normalizedRelativePolynomialInteger]
  monicity <;> norm_num

theorem normalizedRelativePolynomialInteger_map :
    normalizedRelativePolynomialInteger.map
        (algebraMap (NumberField.RingOfIntegers Q.K) Q.K) =
      normalizedRelativePolynomial := by
  have hcoefficient :
      algebraMap (NumberField.RingOfIntegers Q.K) Q.K
          coefficientInteger = Q.tau := rfl
  have htwo :
      algebraMap (NumberField.RingOfIntegers Q.K) Q.K 2 = 2 := by
    exact map_ofNat _ 2
  have hthree :
      algebraMap (NumberField.RingOfIntegers Q.K) Q.K 3 = 3 := by
    exact map_ofNat _ 3
  have hfour :
      algebraMap (NumberField.RingOfIntegers Q.K) Q.K 4 = 4 := by
    exact map_ofNat _ 4
  simp [normalizedRelativePolynomialInteger,
    normalizedRelativePolynomial, hcoefficient, htwo, hthree, hfour]

theorem normalizedInteger_minpoly_relative :
    minpoly (NumberField.RingOfIntegers Q.K) normalizedInteger =
      normalizedRelativePolynomialInteger := by
  apply Polynomial.map_injective
    (algebraMap (NumberField.RingOfIntegers Q.K) Q.K)
    RingOfIntegers.coe_injective
  rw [normalizedRelativePolynomialInteger_map]
  have hInt : IsIntegral (NumberField.RingOfIntegers Q.K)
      normalizedInteger :=
    Algebra.IsIntegral.isIntegral (R := NumberField.RingOfIntegers Q.K)
      normalizedInteger
  have hfield := minpoly.isIntegrallyClosed_eq_field_fractions Q.K M
    hInt
  rw [← hfield]
  change minpoly Q.K normalizedElement = normalizedRelativePolynomial
  exact normalizedElement_minpoly_relative

theorem relative_discriminant_mem_conductor :
    algebraMap (NumberField.RingOfIntegers Q.K)
        (NumberField.RingOfIntegers M) (-8) ∈
      conductor (NumberField.RingOfIntegers Q.K) normalizedInteger := by
  have hfield :
      algebraMap (NumberField.RingOfIntegers M) M
          (algebraMap (NumberField.RingOfIntegers Q.K)
            (NumberField.RingOfIntegers M) (-8)) ∈
        IsLocalization.coeSubmodule M
          (conductor (NumberField.RingOfIntegers Q.K)
            normalizedInteger) := by
    rw [mem_coeSubmodule_conductor]
    intro z
    have hgen : IsIntegral (NumberField.RingOfIntegers Q.K)
        normalizedRelativeMappedPowerBasis.gen := by
      rw [normalizedRelativeMappedPowerBasis_gen]
      exact normalizedElement_isIntegral_int.tower_top
    have hz : IsIntegral (NumberField.RingOfIntegers Q.K) (z : M) :=
      (RingOfIntegers.isIntegral_coe z).tower_top
    have hdisc := Algebra.discr_mul_isIntegral_mem_adjoin Q.K
      (B := normalizedRelativeMappedPowerBasis) hgen hz
    rw [normalizedRelativeMappedPowerBasis_discriminant] at hdisc
    simpa only [normalizedRelativeMappedPowerBasis_gen,
      normalizedInteger_coe, Algebra.smul_def,
      RingOfIntegers.coe_eq_algebraMap, map_intCast, map_neg, map_ofNat,
      IsScalarTower.algebraMap_apply ℤ Q.K M,
      IsScalarTower.algebraMap_apply
        (NumberField.RingOfIntegers Q.K)
        (NumberField.RingOfIntegers M) M] using hdisc
  obtain ⟨z, hz, hzmap⟩ :=
    (IsLocalization.mem_coeSubmodule M
      (conductor (NumberField.RingOfIntegers Q.K)
        normalizedInteger)).mp hfield
  have hz' : z = algebraMap (NumberField.RingOfIntegers Q.K)
      (NumberField.RingOfIntegers M) (-8) :=
    RingOfIntegers.coe_injective hzmap
  simpa only [hz'] using hz

theorem relative_conductor_coprime_at_three :
    (conductor (NumberField.RingOfIntegers Q.K) normalizedInteger).comap
          (algebraMap (NumberField.RingOfIntegers Q.K)
            (NumberField.RingOfIntegers M)) ⊔
        Ideal.span {coefficientTriadicUniformizer} = ⊤ := by
  let I : Ideal (NumberField.RingOfIntegers Q.K) :=
    Ideal.span {coefficientTriadicUniformizer}
  have hIne : I ≠ ⊥ := by
    intro hbot
    have hnorm := coefficientTriadicPrime_absNorm
    change Ideal.absNorm I = 3 at hnorm
    rw [hbot, Ideal.absNorm_bot] at hnorm
    norm_num at hnorm
  have hImax : I.IsMaximal :=
    coefficientTriadicPrime_isPrime.isMaximal hIne
  have hminusEightComap :
      (-8 : NumberField.RingOfIntegers Q.K) ∈
        (conductor (NumberField.RingOfIntegers Q.K)
          normalizedInteger).comap
            (algebraMap (NumberField.RingOfIntegers Q.K)
              (NumberField.RingOfIntegers M)) :=
    relative_discriminant_mem_conductor
  have hthree : (3 : NumberField.RingOfIntegers Q.K) ∈ I := by
    apply (Ideal.span_singleton_le_iff_mem I).mp
    rw [coefficient_span_three_eq_uniformizer_cube]
    exact Ideal.pow_le_self (by norm_num)
  have hminusEightNot :
      (-8 : NumberField.RingOfIntegers Q.K) ∉ I := by
    intro hminusEight
    have hnine : (9 : NumberField.RingOfIntegers Q.K) ∈ I := by
      convert I.mul_mem_left 3 hthree using 1
      norm_num
    have hone : (1 : NumberField.RingOfIntegers Q.K) ∈ I := by
      convert I.add_mem hnine hminusEight using 1
      norm_num
    exact coefficientTriadicPrime_isPrime.ne_top
      ((Ideal.eq_top_iff_one I).mpr hone)
  by_contra hsup
  have heq : I =
      (conductor (NumberField.RingOfIntegers Q.K)
          normalizedInteger).comap
            (algebraMap (NumberField.RingOfIntegers Q.K)
              (NumberField.RingOfIntegers M)) ⊔ I :=
    hImax.eq_of_le hsup le_sup_right
  apply hminusEightNot
  have hle :
      (conductor (NumberField.RingOfIntegers Q.K)
          normalizedInteger).comap
            (algebraMap (NumberField.RingOfIntegers Q.K)
              (NumberField.RingOfIntegers M)) ≤ I := by
    rw [heq]
    exact le_sup_left
  exact hle hminusEightComap

private theorem coefficientTriadicIdeal_ne_bot :
    (Ideal.span {coefficientTriadicUniformizer} :
      Ideal (NumberField.RingOfIntegers Q.K)) ≠ ⊥ := by
  intro hbot
  have hnorm := coefficientTriadicPrime_absNorm
  rw [hbot, Ideal.absNorm_bot] at hnorm
  norm_num at hnorm

private instance coefficientTriadicIdeal_isMaximal :
    (Ideal.span {coefficientTriadicUniformizer} :
      Ideal (NumberField.RingOfIntegers Q.K)).IsMaximal :=
  coefficientTriadicPrime_isPrime.isMaximal coefficientTriadicIdeal_ne_bot

abbrev CoefficientTriadicResidue :=
  NumberField.RingOfIntegers Q.K ⧸
    Ideal.span {coefficientTriadicUniformizer}

noncomputable instance coefficientTriadicResidue_fintype :
    Fintype CoefficientTriadicResidue := Fintype.ofFinite _

private theorem coefficientTriadicResidue_card :
    Fintype.card CoefficientTriadicResidue = 3 := by
  rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
    ← Ideal.absNorm_apply]
  exact coefficientTriadicPrime_absNorm

noncomputable def coefficientTriadicResidueEquiv :
    ZMod 3 ≃+* CoefficientTriadicResidue :=
  ZMod.ringEquivOfPrime CoefficientTriadicResidue Nat.prime_three
    coefficientTriadicResidue_card

private instance coefficientTriadicResidue_charP :
    CharP CoefficientTriadicResidue 3 :=
  CharP.of_ringHom_of_ne_zero
    coefficientTriadicResidueEquiv.toRingHom 3 (by norm_num)

private theorem coefficientInteger_mod_triadic :
    Ideal.Quotient.mk (Ideal.span {coefficientTriadicUniformizer})
        coefficientInteger = 1 := by
  apply Ideal.Quotient.eq.mpr
  change coefficientInteger - 1 ∈
    (Ideal.span {coefficientTriadicUniformizer} :
      Ideal (NumberField.RingOfIntegers Q.K))
  exact Ideal.mem_span_singleton_self coefficientTriadicUniformizer

def triadicResiduePolynomial : Polynomial (ZMod 3) :=
  X ^ 3 + X ^ 2 - 1

theorem triadicResiduePolynomial_irreducible :
    Irreducible triadicResiduePolynomial := by
  have hdegree : triadicResiduePolynomial.natDegree = 3 := by
    simp only [triadicResiduePolynomial]
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (p := triadicResiduePolynomial) ?_ ?_
  · rw [hdegree]
    norm_num
  · intro z
    unfold Polynomial.IsRoot
    simp only [triadicResiduePolynomial, eval_sub, eval_add, eval_pow,
      eval_X, eval_one]
    fin_cases z <;> decide

theorem normalizedInteger_minpoly_mod_triadic :
    Polynomial.map
        (Ideal.Quotient.mk
          (Ideal.span {coefficientTriadicUniformizer}))
        (minpoly (NumberField.RingOfIntegers Q.K) normalizedInteger) =
      Polynomial.mapEquiv coefficientTriadicResidueEquiv
        triadicResiduePolynomial := by
  rw [normalizedInteger_minpoly_relative]
  simp only [normalizedRelativePolynomialInteger,
    triadicResiduePolynomial, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X,
    Polynomial.map_C, Polynomial.mapEquiv_apply]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
  rw [coefficientInteger_mod_triadic]
  simp only [one_pow, mul_one, C_1]
  linear_combination
    (X - X ^ 2) *
      (CharP.cast_eq_zero (Polynomial CoefficientTriadicResidue) 3)

theorem normalizedInteger_minpoly_mod_triadic_irreducible :
    Irreducible
      (Polynomial.map
        (Ideal.Quotient.mk
          (Ideal.span {coefficientTriadicUniformizer}))
        (minpoly (NumberField.RingOfIntegers Q.K) normalizedInteger)) := by
  rw [normalizedInteger_minpoly_mod_triadic]
  exact triadicResiduePolynomial_irreducible.map
    (Polynomial.mapEquiv coefficientTriadicResidueEquiv)

theorem coefficientTriadicIdeal_map_irreducible :
    Irreducible
      ((Ideal.span {coefficientTriadicUniformizer} :
        Ideal (NumberField.RingOfIntegers Q.K)).map
          (algebraMap (NumberField.RingOfIntegers Q.K)
            (NumberField.RingOfIntegers M))) := by
  exact KummerDedekind.Ideal.irreducible_map_of_irreducible_minpoly
    coefficientTriadicIdeal_isMaximal coefficientTriadicIdeal_ne_bot
    relative_conductor_coprime_at_three
    (Algebra.IsIntegral.isIntegral
      (R := NumberField.RingOfIntegers Q.K) normalizedInteger)
    normalizedInteger_minpoly_mod_triadic_irreducible

theorem coefficientTriadicIdeal_map_isPrime :
    ((Ideal.span {coefficientTriadicUniformizer} :
      Ideal (NumberField.RingOfIntegers Q.K)).map
        (algebraMap (NumberField.RingOfIntegers Q.K)
          (NumberField.RingOfIntegers M))).IsPrime := by
  apply Ideal.isPrime_of_prime
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
    coefficientTriadicIdeal_map_irreducible

theorem coefficientTriadicIdeal_map_eq_span_rho :
    (Ideal.span {coefficientTriadicUniformizer} :
      Ideal (NumberField.RingOfIntegers Q.K)).map
        (algebraMap (NumberField.RingOfIntegers Q.K)
          (NumberField.RingOfIntegers M)) =
      Ideal.span {rhoInteger} := by
  have hmap := congrArg
    (Ideal.map (algebraMap (NumberField.RingOfIntegers Q.K)
      (NumberField.RingOfIntegers M)))
    coefficient_span_three_eq_uniformizer_cube
  have hcubes :
      ((Ideal.span {coefficientTriadicUniformizer} :
        Ideal (NumberField.RingOfIntegers Q.K)).map
          (algebraMap (NumberField.RingOfIntegers Q.K)
            (NumberField.RingOfIntegers M))) ^ 3 =
        Ideal.span {rhoInteger} ^ 3 := by
    calc
      _ = Ideal.span {(3 : NumberField.RingOfIntegers M)} := by
        symm
        simpa only [Ideal.map_span, Set.image_singleton, map_ofNat,
          Ideal.map_pow] using hmap
      _ = Ideal.span {rhoInteger} ^ 3 :=
        span_three_eq_span_rho_cube
  exact pow_left_injective (by norm_num : 3 ≠ 0) hcubes

theorem compositum_prime_over_three_eq_span_rho
    (P : Ideal (NumberField.RingOfIntegers M))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(3 : ℤ)})
      (NumberField.RingOfIntegers M)) :
    P = Ideal.span {rhoInteger} := by
  have hprime : Prime P :=
    Ideal.prime_of_mem_primesOver (by norm_num) hP
  letI : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 3
  have hPthree : P ∣
      Ideal.span {(3 : NumberField.RingOfIntegers M)} := by
    have hmap := (Ideal.liesOver_iff_dvd_map hP.1.ne_top).mp hP.2
    simpa only [Ideal.map_span, Set.image_singleton, map_ofNat] using hmap
  rw [span_three_eq_span_rho_cube] at hPthree
  have hPrho : P ∣ Ideal.span {rhoInteger} :=
    hprime.dvd_of_dvd_pow hPthree
  have hspanPrime : (Ideal.span {rhoInteger} :
      Ideal (NumberField.RingOfIntegers M)).IsPrime := by
    rw [← coefficientTriadicIdeal_map_eq_span_rho]
    exact coefficientTriadicIdeal_map_isPrime
  have hspanNeBot : (Ideal.span {rhoInteger} :
      Ideal (NumberField.RingOfIntegers M)) ≠ ⊥ := by
    rw [← coefficientTriadicIdeal_map_eq_span_rho]
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      coefficientTriadicIdeal_map_irreducible).ne_zero
  exact (hspanPrime.isMaximal hspanNeBot).eq_of_le hP.1.ne_top
    (Ideal.dvd_iff_le.mp hPrho) |>.symm

end

end MazurTorsion.XOneEighteenTwoDivisionTriadicLift
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D59 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D68 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenCoefficientDyadicSelmer.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open IsDedekindDomain NumberField Ideal RingOfIntegers
  UniqueFactorizationMonoid

namespace MazurTorsion.XOneEighteenCoefficientDyadicSelmer

noncomputable section

open EllipticCurves.X18SelmerCardinality
open MazurTorsion.XOneEighteenCoefficientFieldArithmetic
open MazurTorsion.XOneEighteenTwoDivisionPrincipalSmallPrimes

abbrev K := MazurTorsion.XOneEighteenRealCubicQuotient.K

def coefficientDyadicSupport : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | v.valuation K 2 ≠ 1}

abbrev DyadicSelmerK :=
  selmerGroup (R := 𝓞 K) (K := K)
    (S := coefficientDyadicSupport) (n := 2)

private instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

private noncomputable def chosenPrimeTwo :
    Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K) :=
  letI : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 2
  Classical.choice inferInstance

def coefficientPrimeTwo : HeightOneSpectrum (𝓞 K) :=
  .ofPrime (Ideal.prime_of_mem_primesOver (by norm_num)
    chosenPrimeTwo.property)

@[simp] theorem coefficientPrimeTwo_asIdeal :
    coefficientPrimeTwo.asIdeal = chosenPrimeTwo := rfl

theorem coefficientPrimeTwo_mem_primesOver :
    coefficientPrimeTwo.asIdeal ∈
      Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K) := by
  simpa only [coefficientPrimeTwo_asIdeal] using chosenPrimeTwo.property

private theorem absNorm_prime_over_two
    (P : Ideal (𝓞 K))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K)) :
    P.absNorm = 8 := by
  letI : P.IsPrime := hP.1
  letI : P.LiesOver (Ideal.span {(2 : ℤ)}) := hP.2
  rw [← Ideal.pow_inertiaDeg 2 P,
    coefficient_inertiaDeg_eq_three_at_two P hP]
  norm_num

private theorem absNorm_span_two :
    Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 8 := by
  calc
    Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) =
        2 ^ Module.finrank ℤ (𝓞 K) := by
      simpa using (Ideal.absNorm_span_natCast (S := 𝓞 K) 2)
    _ = 8 := by
      rw [RingOfIntegers.rank, finrank_K_over_rat]
      norm_num

private theorem prime_over_two_dvd_span
    (P : Ideal (𝓞 K))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K)) :
    P ∣ Ideal.span {(2 : 𝓞 K)} := by
  letI : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 2
  have hmap := (Ideal.liesOver_iff_dvd_map hP.1.ne_top).mp hP.2
  simpa only [Ideal.map_span, Set.image_singleton, map_ofNat] using hmap

private theorem eq_span_two_of_mem_primesOver
    (P : Ideal (𝓞 K))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K)) :
    P = Ideal.span {(2 : 𝓞 K)} := by
  obtain ⟨J, hJ⟩ := prime_over_two_dvd_span P hP
  have hnorm := congrArg Ideal.absNorm hJ
  rw [map_mul, absNorm_prime_over_two P hP, absNorm_span_two] at hnorm
  have hJnorm : J.absNorm = 1 := by omega
  have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJnorm
  rw [hJtop, mul_top] at hJ
  exact hJ.symm

theorem coefficientPrimeTwo_span :
    coefficientPrimeTwo.asIdeal = Ideal.span {(2 : 𝓞 K)} :=
  eq_span_two_of_mem_primesOver _ coefficientPrimeTwo_mem_primesOver

private theorem mem_coefficientDyadicSupport_iff
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ coefficientDyadicSupport ↔ (2 : 𝓞 K) ∈ v.asIdeal := by
  rw [coefficientDyadicSupport, Set.mem_setOf_eq]
  constructor
  · intro hv
    by_contra hmem
    exact hv (v.valuation_eq_one_iff_notMem.mpr hmem)
  · intro hmem heq
    exact (v.valuation_eq_one_iff_notMem.mp heq) hmem

theorem coefficientDyadicSupport_eq_singleton :
    coefficientDyadicSupport = {coefficientPrimeTwo} := by
  ext v
  rw [mem_coefficientDyadicSupport_iff, Set.mem_singleton_iff]
  constructor
  · intro htwo
    apply HeightOneSpectrum.ext
    have hspanLe : Ideal.span {(2 : 𝓞 K)} ≤ v.asIdeal := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact htwo
    have hprimeLe : coefficientPrimeTwo.asIdeal ≤ v.asIdeal := by
      simpa only [coefficientPrimeTwo_span] using hspanLe
    exact
      (coefficientPrimeTwo.isMaximal.eq_of_le v.isPrime.ne_top hprimeLe).symm
  · intro hv
    subst v
    rw [coefficientPrimeTwo_span]
    exact Ideal.subset_span (Set.mem_singleton 2)

def coefficientDyadicPlaceEquiv : Fin 1 ≃ coefficientDyadicSupport where
  toFun _ := ⟨coefficientPrimeTwo, by
    rw [coefficientDyadicSupport_eq_singleton]
    exact Set.mem_singleton _⟩
  invFun _ := 0
  left_inv i := Fin.ext (by omega)
  right_inv v := by
    apply Subtype.ext
    have hvMem : (v : HeightOneSpectrum (𝓞 K)) ∈
        ({coefficientPrimeTwo} : Set (HeightOneSpectrum (𝓞 K))) := by
      rw [← coefficientDyadicSupport_eq_singleton]
      exact v.property
    have hv : (v : HeightOneSpectrum (𝓞 K)) = coefficientPrimeTwo :=
      Set.mem_singleton_iff.mp hvMem
    exact hv.symm

theorem natCard_coefficientDyadicSupport :
    Nat.card coefficientDyadicSupport = 1 := by
  calc
    Nat.card coefficientDyadicSupport = Nat.card (Fin 1) :=
      (Nat.card_congr coefficientDyadicPlaceEquiv).symm
    _ = 1 := Nat.card_fin 1

private theorem two_ne_zero : (2 : K) ≠ 0 := by norm_num

def twoSquareclass : Units.modPow K 2 :=
  QuotientGroup.mk (Units.mk0 (2 : K) two_ne_zero)

theorem twoSquareclass_mem : twoSquareclass ∈ DyadicSelmerK := by
  intro v hv
  change v.valuationOfNeZeroMod 2
      (QuotientGroup.mk (Units.mk0 (2 : K) two_ne_zero)) = 1
  rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
  have hval : v.valuation K (2 : K) = 1 := by
    by_contra hne
    exact hv hne
  have hvalUnit :
      v.valuationOfNeZero (Units.mk0 (2 : K) two_ne_zero) = 1 := by
    rw [v.valuationOfNeZero_eq_iff]
    simpa only [Units.val_mk0, WithZero.coe_one] using hval
  rw [hvalUnit]
  simp

def dyadicTwo : DyadicSelmerK := ⟨twoSquareclass, twoSquareclass_mem⟩

private theorem coefficientPrimeTwo_valuation_two :
    coefficientPrimeTwo.valuation K (2 : K) =
      WithZero.exp (-1 : ℤ) := by
  calc
    coefficientPrimeTwo.valuation K (2 : K) =
        coefficientPrimeTwo.intValuation (2 : 𝓞 K) := by
      simpa only [map_ofNat] using
        coefficientPrimeTwo.valuation_of_algebraMap (K := K) (2 : 𝓞 K)
    _ = WithZero.exp (-1 : ℤ) := by
      rw [coefficientPrimeTwo.intValuation_eq_exp_neg_multiplicity
          (by norm_num), coefficientPrimeTwo_span]
      simp
      rw [← coefficientPrimeTwo_span]
      exact coefficientPrimeTwo.irreducible.multiplicity_self

private theorem coefficientPrimeTwo_valuationOfNeZero_two :
    coefficientPrimeTwo.valuationOfNeZero
        (Units.mk0 (2 : K) two_ne_zero) =
      Multiplicative.ofAdd (-1 : ℤ) := by
  rw [coefficientPrimeTwo.valuationOfNeZero_eq_iff]
  change coefficientPrimeTwo.valuation K (2 : K) =
    WithZero.exp (-1 : ℤ)
  exact coefficientPrimeTwo_valuation_two

private theorem eq_one_or_parityOne (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = parityOne := by
  cases z with
  | ofAdd z =>
      fin_cases z
      · left
        apply Multiplicative.toAdd.injective
        rfl
      · right
        rfl

private theorem dyadicTwo_valuation_ne_one :
    supportValuation (R := 𝓞 K) (K := K)
      coefficientDyadicSupport 2 dyadicTwo
        ⟨coefficientPrimeTwo, by
          rw [coefficientDyadicSupport_eq_singleton]
          exact Set.mem_singleton _⟩ ≠ 1 := by
  intro hone
  have hdvd : (2 : ℤ) ∣ Multiplicative.toAdd
      (coefficientPrimeTwo.valuationOfNeZero
        (Units.mk0 (2 : K) two_ne_zero)) := by
    apply (HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
      coefficientPrimeTwo 2 (Units.mk0 (2 : K) two_ne_zero)).mp
    exact hone
  rw [coefficientPrimeTwo_valuationOfNeZero_two] at hdvd
  norm_num at hdvd

private theorem dyadicTwo_valuation_eq_parityOne :
    supportValuation (R := 𝓞 K) (K := K)
      coefficientDyadicSupport 2 dyadicTwo
        ⟨coefficientPrimeTwo, by
          rw [coefficientDyadicSupport_eq_singleton]
          exact Set.mem_singleton _⟩ = parityOne := by
  rcases eq_one_or_parityOne
      (supportValuation (R := 𝓞 K) (K := K)
        coefficientDyadicSupport 2 dyadicTwo
          ⟨coefficientPrimeTwo, by
            rw [coefficientDyadicSupport_eq_singleton]
            exact Set.mem_singleton _⟩) with h | h
  · exact False.elim (dyadicTwo_valuation_ne_one h)
  · exact h

theorem coefficientSupportValuation_surjective :
    Function.Surjective
      (supportValuation (R := 𝓞 K) (K := K)
        coefficientDyadicSupport 2) := by
  intro y
  let vTwo : coefficientDyadicSupport :=
    ⟨coefficientPrimeTwo, by
      rw [coefficientDyadicSupport_eq_singleton]
      exact Set.mem_singleton _⟩
  rcases eq_one_or_parityOne (y vTwo) with hy | hy
  · refine ⟨1, ?_⟩
    funext v
    have hv : v = vTwo := by
      apply Subtype.ext
      have hvMem : (v : HeightOneSpectrum (𝓞 K)) ∈
          ({coefficientPrimeTwo} : Set (HeightOneSpectrum (𝓞 K))) := by
        rw [← coefficientDyadicSupport_eq_singleton]
        exact v.property
      have hv' : (v : HeightOneSpectrum (𝓞 K)) = coefficientPrimeTwo :=
        Set.mem_singleton_iff.mp hvMem
      simpa only [vTwo] using hv'
    subst v
    simpa only [map_one, Pi.one_apply] using hy.symm
  · refine ⟨dyadicTwo, ?_⟩
    funext v
    have hv : v = vTwo := by
      apply Subtype.ext
      have hvMem : (v : HeightOneSpectrum (𝓞 K)) ∈
          ({coefficientPrimeTwo} : Set (HeightOneSpectrum (𝓞 K))) := by
        rw [← coefficientDyadicSupport_eq_singleton]
        exact v.property
      have hv' : (v : HeightOneSpectrum (𝓞 K)) = coefficientPrimeTwo :=
        Set.mem_singleton_iff.mp hvMem
      simpa only [vTwo] using hv'
    subst v
    exact dyadicTwo_valuation_eq_parityOne.trans hy.symm

theorem natCard_dyadicSelmerK : Nat.card DyadicSelmerK = 16 := by
  letI : IsPrincipalIdealRing (𝓞 K) :=
    coefficientRingOfIntegers_isPrincipal
  letI : Subsingleton (ClassGroup (𝓞 K)) := inferInstance
  letI : Fact (0 < (2 : ℕ)) := ⟨by norm_num⟩
  letI : NeZero (2 : ℕ) := ⟨by norm_num⟩
  letI : Finite coefficientDyadicSupport :=
    Nat.finite_of_card_ne_zero
      (natCard_coefficientDyadicSupport.trans_ne (by norm_num))
  letI : Finite (Units.modPow (𝓞 K) 2) :=
    Nat.finite_of_card_ne_zero
      (natCard_coefficientUnitsModSq.trans_ne (by norm_num))
  have hempty :
      Nat.card
          (selmerGroup (R := 𝓞 K) (K := K)
            (S := (∅ : Set (HeightOneSpectrum (𝓞 K)))) (n := 2)) = 8 :=
    (natCard_emptySelmer_eq_unitsModPow
      (R := 𝓞 K) (K := K) 2).trans natCard_coefficientUnitsModSq
  letI : Finite
      (selmerGroup (R := 𝓞 K) (K := K)
        (S := (∅ : Set (HeightOneSpectrum (𝓞 K)))) (n := 2)) :=
    Nat.finite_of_card_ne_zero (hempty.trans_ne (by norm_num))
  rw [natCard_supportedSelmer_eq_of_valuation_surjective
    (R := 𝓞 K) (K := K) coefficientDyadicSupport 2
      coefficientSupportValuation_surjective,
    hempty, natCard_coefficientDyadicSupport]
  norm_num

end

end MazurTorsion.XOneEighteenCoefficientDyadicSelmer
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D68 === -/
