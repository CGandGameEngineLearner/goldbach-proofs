import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D61
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U50
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U52
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U55
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U56

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB28.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D74 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenDyadicValuationCertificate.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial NumberField

namespace MazurTorsion.XOneEighteenDyadicValuationCertificate

noncomputable section

open EllipticCurves.X18SelmerCardinality
open MazurTorsion.XOneEighteenCoefficientDyadicSelmer
open MazurTorsion.XOneEighteenGlobalSelmerBridge
open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionIntegralElements
open MazurTorsion.XOneEighteenTwoDivisionIntegralModel
open MazurTorsion.XOneEighteenTwoDivisionPrincipalSmallPrimes
open MazurTorsion.XOneEighteenTwoDivisionSmallPrimes
open IsDedekindDomain Ideal RingOfIntegers UniqueFactorizationMonoid

private abbrev K := MazurTorsion.XOneEighteenGlobalSelmerBridge.K

private instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

private abbrev OM := NumberField.RingOfIntegers M

private abbrev alphaIdeal : Ideal OM := Ideal.span {alphaInteger}

private abbrev betaIdeal : Ideal OM := Ideal.span {betaInteger}

private def alphaBezoutPolynomial : Polynomial ℤ :=
  X ^ 7 + X ^ 6 + X ^ 3 + 1

private def betaBezoutPolynomial : Polynomial ℤ :=
  X ^ 8 + X ^ 7 + X ^ 4 + X

private def relationBezoutPolynomial : Polynomial ℤ :=
  X ^ 2 + X + 1

private def dyadicBezoutQuotient : Polynomial ℤ :=
  -X ^ 16 + 3 * X ^ 15 - 8 * X ^ 13 + 4 * X ^ 12 +
    15 * X ^ 11 - 12 * X ^ 10 - 13 * X ^ 9 + 20 * X ^ 8 +
    3 * X ^ 7 - 15 * X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 -
    4 * X ^ 3 + 4 * X ^ 2 + 3 * X - 1

private theorem dyadicBezoutPolynomial_identity :
    alphaBezoutPolynomial * alphaPolynomialInt +
        betaBezoutPolynomial * betaPolynomialInt +
      relationBezoutPolynomial * normalizedPolynomialInt =
        1 + 2 * dyadicBezoutQuotient := by
  simp only [alphaBezoutPolynomial, betaBezoutPolynomial,
    relationBezoutPolynomial, dyadicBezoutQuotient,
    alphaPolynomialInt, betaPolynomialInt, normalizedPolynomialInt]
  ring

private theorem alphaInteger_eq_aeval :
    alphaInteger = Polynomial.aeval normalizedInteger alphaPolynomialInt := by
  apply RingOfIntegers.coe_injective
  change alpha =
    (IsScalarTower.toAlgHom ℤ OM M)
      (Polynomial.aeval normalizedInteger alphaPolynomialInt)
  rw [← Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ OM M) normalizedInteger alphaPolynomialInt]
  simpa only [normalizedInteger_coe, IsScalarTower.toAlgHom_apply] using
    alpha_formula

private theorem betaInteger_eq_aeval :
    betaInteger = Polynomial.aeval normalizedInteger betaPolynomialInt := by
  apply RingOfIntegers.coe_injective
  change beta =
    (IsScalarTower.toAlgHom ℤ OM M)
      (Polynomial.aeval normalizedInteger betaPolynomialInt)
  rw [← Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ OM M) normalizedInteger betaPolynomialInt]
  simpa only [normalizedInteger_coe, IsScalarTower.toAlgHom_apply] using
    beta_formula

private theorem dyadicBezout_evaluated :
    Polynomial.aeval normalizedInteger alphaBezoutPolynomial * alphaInteger +
        Polynomial.aeval normalizedInteger betaBezoutPolynomial * betaInteger =
      1 + 2 * Polynomial.aeval normalizedInteger dyadicBezoutQuotient := by
  rw [alphaInteger_eq_aeval, betaInteger_eq_aeval, ← map_mul, ← map_mul]
  have h := congrArg (Polynomial.aeval normalizedInteger)
    dyadicBezoutPolynomial_identity
  simp only [map_add, map_mul, map_one, map_ofNat,
    normalizedInteger_aeval, mul_zero, add_zero] at h
  simpa only [map_mul] using h

private theorem two_mem_alphaIdeal : (2 : OM) ∈ alphaIdeal := by
  rw [← Ideal.span_singleton_le_iff_mem]
  rw [span_two_eq_span_alpha_mul_span_beta_sq]
  exact Ideal.mul_le_left

private theorem two_mem_betaIdeal : (2 : OM) ∈ betaIdeal := by
  rw [← Ideal.span_singleton_le_iff_mem]
  rw [span_two_eq_span_alpha_mul_span_beta_sq]
  exact Ideal.mul_le_right.trans (Ideal.pow_le_self (n := 2) (by norm_num))

private theorem alphaIdeal_ne_betaIdeal : alphaIdeal ≠ betaIdeal := by
  intro hEq
  have hAlpha : alphaInteger ∈ alphaIdeal :=
    Ideal.subset_span (Set.mem_singleton alphaInteger)
  have hBeta : betaInteger ∈ alphaIdeal := by
    rw [hEq]
    exact Ideal.subset_span (Set.mem_singleton betaInteger)
  have hLeft :
      Polynomial.aeval normalizedInteger alphaBezoutPolynomial * alphaInteger +
          Polynomial.aeval normalizedInteger betaBezoutPolynomial * betaInteger ∈
        alphaIdeal :=
    alphaIdeal.add_mem
      (alphaIdeal.mul_mem_left _ hAlpha) (alphaIdeal.mul_mem_left _ hBeta)
  have hTwoMultiple :
      2 * Polynomial.aeval normalizedInteger dyadicBezoutQuotient ∈
        alphaIdeal := alphaIdeal.mul_mem_right _ two_mem_alphaIdeal
  have hOne : (1 : OM) ∈ alphaIdeal := by
    rw [dyadicBezout_evaluated] at hLeft
    have hsub := alphaIdeal.sub_mem hLeft hTwoMultiple
    convert hsub using 1
    ring
  have hTop : alphaIdeal = ⊤ := (Ideal.eq_top_iff_one alphaIdeal).mpr hOne
  have hNorm := absNorm_span_alpha
  change Ideal.absNorm alphaIdeal = 8 at hNorm
  rw [hTop, Ideal.absNorm_top] at hNorm
  norm_num at hNorm

private theorem eq_of_dvd_of_absNorm_eq
    {I J : Ideal OM} (hdiv : I ∣ J)
    (hI : I.absNorm = 8) (hJ : J.absNorm = 8) : I = J := by
  obtain ⟨C, hC⟩ := hdiv
  have hnorm := congrArg Ideal.absNorm hC
  rw [map_mul, hI, hJ] at hnorm
  have hCnorm : C.absNorm = 1 := by omega
  have hCtop : C = ⊤ := Ideal.absNorm_eq_one_iff.mp hCnorm
  rw [hCtop, mul_top] at hC
  exact hC.symm

private theorem alphaIdeal_ne_bot : alphaIdeal ≠ ⊥ := by
  intro hbot
  have hnorm := absNorm_span_alpha
  change Ideal.absNorm alphaIdeal = 8 at hnorm
  rw [hbot, Ideal.absNorm_bot] at hnorm
  norm_num at hnorm

private theorem betaIdeal_ne_bot : betaIdeal ≠ ⊥ := by
  intro hbot
  have hnorm := absNorm_span_beta
  change Ideal.absNorm betaIdeal = 8 at hnorm
  rw [hbot, Ideal.absNorm_bot] at hnorm
  norm_num at hnorm

private theorem alphaIdeal_not_isUnit : ¬ IsUnit alphaIdeal := by
  intro hunit
  have htop : alphaIdeal = ⊤ := Ideal.isUnit_iff.mp hunit
  have hnorm := absNorm_span_alpha
  change Ideal.absNorm alphaIdeal = 8 at hnorm
  rw [htop, Ideal.absNorm_top] at hnorm
  norm_num at hnorm

private theorem betaIdeal_not_isUnit : ¬ IsUnit betaIdeal := by
  intro hunit
  have htop : betaIdeal = ⊤ := Ideal.isUnit_iff.mp hunit
  have hnorm := absNorm_span_beta
  change Ideal.absNorm betaIdeal = 8 at hnorm
  rw [htop, Ideal.absNorm_top] at hnorm
  norm_num at hnorm

private theorem primeFactor_mem_primesOver_two
    {P I : Ideal OM} (hP : P.IsPrime) (hPdivI : P ∣ I)
    (hIdivTwo : I ∣ Ideal.span {(2 : OM)}) :
    P ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)}) OM := by
  letI : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 2
  refine ⟨hP, ?_⟩
  apply (Ideal.liesOver_iff_dvd_map hP.ne_top).mpr
  have hPdivTwo : P ∣ Ideal.span {(2 : OM)} := hPdivI.trans hIdivTwo
  simpa only [Ideal.map_span, Set.image_singleton, map_ofNat] using hPdivTwo

private theorem alphaIdeal_isPrime : alphaIdeal.IsPrime := by
  obtain ⟨P, hPirr, hPdiv⟩ :=
    WfDvdMonoid.exists_irreducible_factor alphaIdeal_not_isUnit
      alphaIdeal_ne_bot
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr)
  have hAlphaDivTwo : alphaIdeal ∣ Ideal.span {(2 : OM)} :=
    ⟨betaIdeal ^ 2, span_two_eq_span_alpha_mul_span_beta_sq⟩
  have hPover := primeFactor_mem_primesOver_two hPprime hPdiv hAlphaDivTwo
  rcases prime_over_two_eq_span_alpha_or_beta P hPover with hEq | hEq
  · simpa only [hEq] using hPprime
  · have hBetaDivAlpha : betaIdeal ∣ alphaIdeal := by simpa only [hEq] using hPdiv
    have hBetaAlpha : betaIdeal = alphaIdeal :=
      eq_of_dvd_of_absNorm_eq hBetaDivAlpha absNorm_span_beta absNorm_span_alpha
    exact False.elim (alphaIdeal_ne_betaIdeal hBetaAlpha.symm)

private theorem betaIdeal_isPrime : betaIdeal.IsPrime := by
  obtain ⟨P, hPirr, hPdiv⟩ :=
    WfDvdMonoid.exists_irreducible_factor betaIdeal_not_isUnit
      betaIdeal_ne_bot
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr)
  have hBetaDivTwo : betaIdeal ∣ Ideal.span {(2 : OM)} := by
    refine ⟨alphaIdeal * betaIdeal, ?_⟩
    simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using
      span_two_eq_span_alpha_mul_span_beta_sq
  have hPover := primeFactor_mem_primesOver_two hPprime hPdiv hBetaDivTwo
  rcases prime_over_two_eq_span_alpha_or_beta P hPover with hEq | hEq
  · have hAlphaDivBeta : alphaIdeal ∣ betaIdeal := by simpa only [hEq] using hPdiv
    have hAlphaBeta : alphaIdeal = betaIdeal :=
      eq_of_dvd_of_absNorm_eq hAlphaDivBeta absNorm_span_alpha absNorm_span_beta
    exact False.elim (alphaIdeal_ne_betaIdeal hAlphaBeta)
  · simpa only [hEq] using hPprime

private def absoluteAlphaPrime : HeightOneSpectrum OM where
  asIdeal := alphaIdeal
  isPrime := alphaIdeal_isPrime
  ne_bot := alphaIdeal_ne_bot

private def absoluteBetaPrime : HeightOneSpectrum OM where
  asIdeal := betaIdeal
  isPrime := betaIdeal_isPrime
  ne_bot := betaIdeal_ne_bot

private def relativeAbsolutePlaceEquiv :
    HeightOneSpectrum RelativeIntegers ≃ HeightOneSpectrum OM :=
  HeightOneSpectrum.equivOfRingEquiv relativeIntegersEquiv

private def relativeAlphaPrime : HeightOneSpectrum RelativeIntegers :=
  relativeAbsolutePlaceEquiv.symm absoluteAlphaPrime

private def relativeBetaPrime : HeightOneSpectrum RelativeIntegers :=
  relativeAbsolutePlaceEquiv.symm absoluteBetaPrime

private theorem relativeAlphaPrime_ne_relativeBetaPrime :
    relativeAlphaPrime ≠ relativeBetaPrime := by
  intro h
  have habs : absoluteAlphaPrime = absoluteBetaPrime := by
    simpa [relativeAlphaPrime, relativeBetaPrime] using
      congrArg relativeAbsolutePlaceEquiv h
  exact alphaIdeal_ne_betaIdeal (HeightOneSpectrum.ext_iff.mp habs)

private def relativeAlphaInteger : RelativeIntegers :=
  relativeIntegersEquiv.symm alphaInteger

private def relativeBetaInteger : RelativeIntegers :=
  relativeIntegersEquiv.symm betaInteger

@[simp] private theorem relativeIntegersEquiv_relativeAlphaInteger :
    relativeIntegersEquiv relativeAlphaInteger = alphaInteger := by
  simp [relativeAlphaInteger]

@[simp] private theorem relativeIntegersEquiv_relativeBetaInteger :
    relativeIntegersEquiv relativeBetaInteger = betaInteger := by
  simp [relativeBetaInteger]

private theorem relativeAlphaPrime_span :
    relativeAlphaPrime.asIdeal = Ideal.span {relativeAlphaInteger} := by
  have hmap :
      (Ideal.span {relativeAlphaInteger}).map
          relativeIntegersEquiv.toRingHom = alphaIdeal := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {relativeIntegersEquiv relativeAlphaInteger} = alphaIdeal
    rw [relativeIntegersEquiv_relativeAlphaInteger]
  change alphaIdeal.comap relativeIntegersEquiv.toRingHom =
    Ideal.span {relativeAlphaInteger}
  rw [← hmap]
  exact Ideal.comap_map_of_bijective
    relativeIntegersEquiv.toRingHom relativeIntegersEquiv.bijective

private theorem relativeBetaPrime_span :
    relativeBetaPrime.asIdeal = Ideal.span {relativeBetaInteger} := by
  have hmap :
      (Ideal.span {relativeBetaInteger}).map
          relativeIntegersEquiv.toRingHom = betaIdeal := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {relativeIntegersEquiv relativeBetaInteger} = betaIdeal
    rw [relativeIntegersEquiv_relativeBetaInteger]
  change betaIdeal.comap relativeIntegersEquiv.toRingHom =
    Ideal.span {relativeBetaInteger}
  rw [← hmap]
  exact Ideal.comap_map_of_bijective
    relativeIntegersEquiv.toRingHom relativeIntegersEquiv.bijective

private theorem relativeAlphaInteger_coe :
    algebraMap RelativeIntegers M relativeAlphaInteger = alpha := by
  have h := IsIntegralClosure.algebraMap_equiv
    (𝓞 K) RelativeIntegers M (𝓞 M) relativeAlphaInteger
  simpa [relativeIntegersEquiv, relativeAlphaInteger] using h.symm

private theorem relativeBetaInteger_coe :
    algebraMap RelativeIntegers M relativeBetaInteger = beta := by
  have h := IsIntegralClosure.algebraMap_equiv
    (𝓞 K) RelativeIntegers M (𝓞 M) relativeBetaInteger
  simpa [relativeIntegersEquiv, relativeBetaInteger] using h.symm

private theorem relativeIntegersEquiv_algebraMap (x : 𝓞 K) :
    relativeIntegersEquiv
        (algebraMap (𝓞 K) RelativeIntegers x) =
      algebraMap (𝓞 K) (𝓞 M) x := by
  apply RingOfIntegers.coe_injective
  calc
    algebraMap (𝓞 M) M
        (relativeIntegersEquiv
          (algebraMap (𝓞 K) RelativeIntegers x)) =
        algebraMap RelativeIntegers M
          (algebraMap (𝓞 K) RelativeIntegers x) := by
      exact IsIntegralClosure.algebraMap_equiv
        (𝓞 K) RelativeIntegers M (𝓞 M)
          (algebraMap (𝓞 K) RelativeIntegers x)
    _ = algebraMap (𝓞 K) M x :=
      IsScalarTower.algebraMap_apply (𝓞 K) RelativeIntegers M x
    _ = algebraMap (𝓞 M) M
        (algebraMap (𝓞 K) (𝓞 M) x) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M]

private theorem relativeAlphaPrime_below :
    relativeAlphaPrime.under (𝓞 K) = coefficientPrimeTwo := by
  apply HeightOneSpectrum.ext
  symm
  apply coefficientPrimeTwo.isMaximal.eq_of_le
    (relativeAlphaPrime.under (𝓞 K)).isPrime.ne_top
  rw [coefficientPrimeTwo_span, Ideal.span_singleton_le_iff_mem]
  change relativeIntegersEquiv
      (algebraMap (𝓞 K) RelativeIntegers 2) ∈ alphaIdeal
  rw [relativeIntegersEquiv_algebraMap]
  exact two_mem_alphaIdeal

private theorem relativeBetaPrime_below :
    relativeBetaPrime.under (𝓞 K) = coefficientPrimeTwo := by
  apply HeightOneSpectrum.ext
  symm
  apply coefficientPrimeTwo.isMaximal.eq_of_le
    (relativeBetaPrime.under (𝓞 K)).isPrime.ne_top
  rw [coefficientPrimeTwo_span, Ideal.span_singleton_le_iff_mem]
  change relativeIntegersEquiv
      (algebraMap (𝓞 K) RelativeIntegers 2) ∈ betaIdeal
  rw [relativeIntegersEquiv_algebraMap]
  exact two_mem_betaIdeal

private theorem relativeAlphaPrime_mem :
    relativeAlphaPrime ∈ compositumDyadicSupport := by
  rw [compositumDyadicSupport,
    HeightOneSpectrum.mem_primesAbove_iff,
    coefficientDyadicSupport_eq_singleton,
    Set.mem_singleton_iff]
  exact relativeAlphaPrime_below

private theorem relativeBetaPrime_mem :
    relativeBetaPrime ∈ compositumDyadicSupport := by
  rw [compositumDyadicSupport,
    HeightOneSpectrum.mem_primesAbove_iff,
    coefficientDyadicSupport_eq_singleton,
    Set.mem_singleton_iff]
  exact relativeBetaPrime_below

private theorem relative_prime_eq_alpha_or_beta
    (w : HeightOneSpectrum RelativeIntegers)
    (hw : w ∈ compositumDyadicSupport) :
    w = relativeAlphaPrime ∨ w = relativeBetaPrime := by
  have hwBelow : w.under (𝓞 K) = coefficientPrimeTwo := by
    rw [compositumDyadicSupport,
      HeightOneSpectrum.mem_primesAbove_iff,
      coefficientDyadicSupport_eq_singleton,
      Set.mem_singleton_iff] at hw
    exact hw
  let P : HeightOneSpectrum OM := relativeAbsolutePlaceEquiv w
  have htwoRelative :
      algebraMap (𝓞 K) RelativeIntegers (2 : 𝓞 K) ∈ w.asIdeal := by
    change (2 : 𝓞 K) ∈ (w.under (𝓞 K)).asIdeal
    rw [hwBelow, coefficientPrimeTwo_span]
    exact Ideal.subset_span (Set.mem_singleton (2 : 𝓞 K))
  have htwoAbsolute : (2 : OM) ∈ P.asIdeal := by
    change relativeIntegersEquiv.symm (2 : OM) ∈ w.asIdeal
    have hmap := relativeIntegersEquiv_algebraMap (2 : 𝓞 K)
    have hsymm :
        relativeIntegersEquiv.symm (2 : OM) =
          algebraMap (𝓞 K) RelativeIntegers (2 : 𝓞 K) := by
      apply relativeIntegersEquiv.injective
      exact (relativeIntegersEquiv.apply_symm_apply (2 : OM)).trans hmap.symm
    rw [hsymm]
    exact htwoRelative
  have hPover : P.asIdeal ∈
      Ideal.primesOver (Ideal.span {(2 : ℤ)}) OM := by
    letI : (Ideal.span {(2 : ℤ)}).IsMaximal :=
      Int.ideal_span_isMaximal_of_prime 2
    refine ⟨P.isPrime, ?_⟩
    apply (Ideal.liesOver_iff_dvd_map P.isPrime.ne_top).mpr
    rw [Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem]
    exact htwoAbsolute
  rcases prime_over_two_eq_span_alpha_or_beta P.asIdeal hPover with hP | hP
  · left
    apply relativeAbsolutePlaceEquiv.injective
    apply HeightOneSpectrum.ext
    simpa only [relativeAlphaPrime, Equiv.apply_symm_apply,
      absoluteAlphaPrime] using hP
  · right
    apply relativeAbsolutePlaceEquiv.injective
    apply HeightOneSpectrum.ext
    simpa only [relativeBetaPrime, Equiv.apply_symm_apply,
      absoluteBetaPrime] using hP

private def dyadicPlaceMap : Fin 2 → compositumDyadicSupport
  | 0 => ⟨relativeAlphaPrime, relativeAlphaPrime_mem⟩
  | 1 => ⟨relativeBetaPrime, relativeBetaPrime_mem⟩

private theorem dyadicPlaceMap_injective :
    Function.Injective dyadicPlaceMap := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (relativeAlphaPrime_ne_relativeBetaPrime
      (congrArg Subtype.val hij))
  · exact False.elim (relativeAlphaPrime_ne_relativeBetaPrime
      (congrArg Subtype.val hij).symm)
  · rfl

private theorem dyadicPlaceMap_surjective :
    Function.Surjective dyadicPlaceMap := by
  intro w
  rcases relative_prime_eq_alpha_or_beta w w.property with hw | hw
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    exact hw.symm
  · refine ⟨1, ?_⟩
    apply Subtype.ext
    exact hw.symm

private def dyadicPlaceEquiv : Fin 2 ≃ compositumDyadicSupport :=
  Equiv.ofBijective dyadicPlaceMap
    ⟨dyadicPlaceMap_injective, dyadicPlaceMap_surjective⟩

private theorem alpha_ne_zero : alpha ≠ 0 := by
  intro hz
  have h := norm_alpha
  rw [hz, Algebra.norm_zero] at h
  norm_num at h

private theorem beta_ne_zero : beta ≠ 0 := by
  intro hz
  have h := norm_beta
  rw [hz, Algebra.norm_zero] at h
  have htau : Q.tau + 1 ≠ 0 := by
    have ht :=
      MazurTorsion.XOneEighteenRealCubicQuotient.rational_add_tau_ne_zero
        (1 : ℚ)
    change (1 : K) + Q.tau ≠ 0 at ht
    simpa only [add_comm] using ht
  apply htau
  linear_combination (-1 / 2) * h

private theorem relativeAlphaInteger_ne_zero : relativeAlphaInteger ≠ 0 := by
  intro hz
  have h := congrArg (algebraMap RelativeIntegers M) hz
  rw [relativeAlphaInteger_coe, map_zero] at h
  exact alpha_ne_zero h

private theorem relativeBetaInteger_ne_zero : relativeBetaInteger ≠ 0 := by
  intro hz
  have h := congrArg (algebraMap RelativeIntegers M) hz
  rw [relativeBetaInteger_coe, map_zero] at h
  exact beta_ne_zero h

private theorem relativeAlphaInteger_not_mem_betaPrime :
    relativeAlphaInteger ∉ relativeBetaPrime.asIdeal := by
  intro hmem
  have hle : relativeAlphaPrime.asIdeal ≤ relativeBetaPrime.asIdeal := by
    rw [relativeAlphaPrime_span, Ideal.span_singleton_le_iff_mem]
    exact hmem
  have hideals :
      relativeAlphaPrime.asIdeal = relativeBetaPrime.asIdeal :=
    relativeAlphaPrime.isMaximal.eq_of_le
      relativeBetaPrime.isPrime.ne_top hle
  exact relativeAlphaPrime_ne_relativeBetaPrime
    (HeightOneSpectrum.ext hideals)

private theorem relativeBetaInteger_not_mem_alphaPrime :
    relativeBetaInteger ∉ relativeAlphaPrime.asIdeal := by
  intro hmem
  have hle : relativeBetaPrime.asIdeal ≤ relativeAlphaPrime.asIdeal := by
    rw [relativeBetaPrime_span, Ideal.span_singleton_le_iff_mem]
    exact hmem
  have hideals :
      relativeBetaPrime.asIdeal = relativeAlphaPrime.asIdeal :=
    relativeBetaPrime.isMaximal.eq_of_le
      relativeAlphaPrime.isPrime.ne_top hle
  exact relativeAlphaPrime_ne_relativeBetaPrime
    (HeightOneSpectrum.ext hideals).symm

private theorem alphaSquareclass_mem : alphaSquareclass ∈ DyadicSelmerM := by
  intro w hw
  rw [alphaSquareclass, fieldSquareclass,
    HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
  have hwne : w ≠ relativeAlphaPrime := by
    intro heq
    apply hw
    simpa only [heq] using relativeAlphaPrime_mem
  have hnotmem : relativeAlphaInteger ∉ w.asIdeal := by
    intro hmem
    have hle : relativeAlphaPrime.asIdeal ≤ w.asIdeal := by
      rw [relativeAlphaPrime_span, Ideal.span_singleton_le_iff_mem]
      exact hmem
    have hideals : relativeAlphaPrime.asIdeal = w.asIdeal :=
      relativeAlphaPrime.isMaximal.eq_of_le w.isPrime.ne_top hle
    exact hwne (HeightOneSpectrum.ext hideals.symm)
  have hval : w.valuation M alpha = 1 := by
    rw [← relativeAlphaInteger_coe]
    exact w.valuation_eq_one_iff_notMem.mpr hnotmem
  have hvalUnit :
      w.valuationOfNeZero (Units.mk0 alpha alpha_ne_zero) = 1 := by
    rw [w.valuationOfNeZero_eq_iff]
    simpa only [Units.val_mk0, WithZero.coe_one] using hval
  rw [hvalUnit]
  simp

private theorem betaSquareclass_mem : betaSquareclass ∈ DyadicSelmerM := by
  intro w hw
  rw [betaSquareclass, fieldSquareclass,
    HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
  have hwne : w ≠ relativeBetaPrime := by
    intro heq
    apply hw
    simpa only [heq] using relativeBetaPrime_mem
  have hnotmem : relativeBetaInteger ∉ w.asIdeal := by
    intro hmem
    have hle : relativeBetaPrime.asIdeal ≤ w.asIdeal := by
      rw [relativeBetaPrime_span, Ideal.span_singleton_le_iff_mem]
      exact hmem
    have hideals : relativeBetaPrime.asIdeal = w.asIdeal :=
      relativeBetaPrime.isMaximal.eq_of_le w.isPrime.ne_top hle
    exact hwne (HeightOneSpectrum.ext hideals.symm)
  have hval : w.valuation M beta = 1 := by
    rw [← relativeBetaInteger_coe]
    exact w.valuation_eq_one_iff_notMem.mpr hnotmem
  have hvalUnit :
      w.valuationOfNeZero (Units.mk0 beta beta_ne_zero) = 1 := by
    rw [w.valuationOfNeZero_eq_iff]
    simpa only [Units.val_mk0, WithZero.coe_one] using hval
  rw [hvalUnit]
  simp

private def supportedAlpha : DyadicSelmerM :=
  ⟨alphaSquareclass, alphaSquareclass_mem⟩

private def supportedBeta : DyadicSelmerM :=
  ⟨betaSquareclass, betaSquareclass_mem⟩

private theorem relativeAlphaPrime_valuation_alpha :
    relativeAlphaPrime.valuation M alpha = WithZero.exp (-1 : ℤ) := by
  calc
    relativeAlphaPrime.valuation M alpha =
        relativeAlphaPrime.valuation M
          (algebraMap RelativeIntegers M relativeAlphaInteger) := by
      rw [relativeAlphaInteger_coe]
    _ = relativeAlphaPrime.intValuation relativeAlphaInteger := by
      exact relativeAlphaPrime.valuation_of_algebraMap
        (K := M) relativeAlphaInteger
    _ = WithZero.exp (-1 : ℤ) :=
      relativeAlphaPrime.intValuation_singleton
        relativeAlphaInteger_ne_zero relativeAlphaPrime_span

private theorem relativeBetaPrime_valuation_beta :
    relativeBetaPrime.valuation M beta = WithZero.exp (-1 : ℤ) := by
  calc
    relativeBetaPrime.valuation M beta =
        relativeBetaPrime.valuation M
          (algebraMap RelativeIntegers M relativeBetaInteger) := by
      rw [relativeBetaInteger_coe]
    _ = relativeBetaPrime.intValuation relativeBetaInteger := by
      exact relativeBetaPrime.valuation_of_algebraMap
        (K := M) relativeBetaInteger
    _ = WithZero.exp (-1 : ℤ) :=
      relativeBetaPrime.intValuation_singleton
        relativeBetaInteger_ne_zero relativeBetaPrime_span

private theorem relativeAlphaPrime_valuation_beta :
    relativeAlphaPrime.valuation M beta = 1 := by
  rw [← relativeBetaInteger_coe]
  exact relativeAlphaPrime.valuation_eq_one_iff_notMem.mpr
    relativeBetaInteger_not_mem_alphaPrime

private theorem relativeBetaPrime_valuation_alpha :
    relativeBetaPrime.valuation M alpha = 1 := by
  rw [← relativeAlphaInteger_coe]
  exact relativeBetaPrime.valuation_eq_one_iff_notMem.mpr
    relativeAlphaInteger_not_mem_betaPrime

private theorem relativeAlphaPrime_valuationOfNeZero_alpha :
    relativeAlphaPrime.valuationOfNeZero
        (Units.mk0 alpha alpha_ne_zero) =
      Multiplicative.ofAdd (-1 : ℤ) := by
  rw [relativeAlphaPrime.valuationOfNeZero_eq_iff]
  change relativeAlphaPrime.valuation M alpha = WithZero.exp (-1 : ℤ)
  exact relativeAlphaPrime_valuation_alpha

private theorem relativeBetaPrime_valuationOfNeZero_beta :
    relativeBetaPrime.valuationOfNeZero
        (Units.mk0 beta beta_ne_zero) =
      Multiplicative.ofAdd (-1 : ℤ) := by
  rw [relativeBetaPrime.valuationOfNeZero_eq_iff]
  change relativeBetaPrime.valuation M beta = WithZero.exp (-1 : ℤ)
  exact relativeBetaPrime_valuation_beta

private theorem relativeAlphaPrime_valuationOfNeZero_beta :
    relativeAlphaPrime.valuationOfNeZero
        (Units.mk0 beta beta_ne_zero) = 1 := by
  rw [relativeAlphaPrime.valuationOfNeZero_eq_iff]
  simpa only [Units.val_mk0, WithZero.coe_one] using
    relativeAlphaPrime_valuation_beta

private theorem relativeBetaPrime_valuationOfNeZero_alpha :
    relativeBetaPrime.valuationOfNeZero
        (Units.mk0 alpha alpha_ne_zero) = 1 := by
  rw [relativeBetaPrime.valuationOfNeZero_eq_iff]
  simpa only [Units.val_mk0, WithZero.coe_one] using
    relativeBetaPrime_valuation_alpha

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

private theorem supportedAlpha_at_alpha_ne_one :
    supportValuation (R := RelativeIntegers) (K := M)
        compositumDyadicSupport 2 supportedAlpha
          ⟨relativeAlphaPrime, relativeAlphaPrime_mem⟩ ≠ 1 := by
  intro hone
  have hdvd : (2 : ℤ) ∣ Multiplicative.toAdd
      (relativeAlphaPrime.valuationOfNeZero
        (Units.mk0 alpha alpha_ne_zero)) := by
    apply (HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
      relativeAlphaPrime 2 (Units.mk0 alpha alpha_ne_zero)).mp
    exact hone
  rw [relativeAlphaPrime_valuationOfNeZero_alpha] at hdvd
  norm_num at hdvd

private theorem supportedBeta_at_beta_ne_one :
    supportValuation (R := RelativeIntegers) (K := M)
        compositumDyadicSupport 2 supportedBeta
          ⟨relativeBetaPrime, relativeBetaPrime_mem⟩ ≠ 1 := by
  intro hone
  have hdvd : (2 : ℤ) ∣ Multiplicative.toAdd
      (relativeBetaPrime.valuationOfNeZero
        (Units.mk0 beta beta_ne_zero)) := by
    apply (HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
      relativeBetaPrime 2 (Units.mk0 beta beta_ne_zero)).mp
    exact hone
  rw [relativeBetaPrime_valuationOfNeZero_beta] at hdvd
  norm_num at hdvd

private theorem supportedAlpha_at_alpha :
    supportValuation (R := RelativeIntegers) (K := M)
        compositumDyadicSupport 2 supportedAlpha
          ⟨relativeAlphaPrime, relativeAlphaPrime_mem⟩ = parityOne := by
  rcases eq_one_or_parityOne
    (supportValuation (R := RelativeIntegers) (K := M)
      compositumDyadicSupport 2 supportedAlpha
        ⟨relativeAlphaPrime, relativeAlphaPrime_mem⟩) with h | h
  · exact False.elim (supportedAlpha_at_alpha_ne_one h)
  · exact h

private theorem supportedBeta_at_beta :
    supportValuation (R := RelativeIntegers) (K := M)
        compositumDyadicSupport 2 supportedBeta
          ⟨relativeBetaPrime, relativeBetaPrime_mem⟩ = parityOne := by
  rcases eq_one_or_parityOne
    (supportValuation (R := RelativeIntegers) (K := M)
      compositumDyadicSupport 2 supportedBeta
        ⟨relativeBetaPrime, relativeBetaPrime_mem⟩) with h | h
  · exact False.elim (supportedBeta_at_beta_ne_one h)
  · exact h

private theorem supportedAlpha_at_beta :
    supportValuation (R := RelativeIntegers) (K := M)
        compositumDyadicSupport 2 supportedAlpha
          ⟨relativeBetaPrime, relativeBetaPrime_mem⟩ = 1 := by
  change relativeBetaPrime.valuationOfNeZeroMod 2 alphaSquareclass = 1
  rw [alphaSquareclass, fieldSquareclass,
    HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
    relativeBetaPrime_valuationOfNeZero_alpha]
  simp

private theorem supportedBeta_at_alpha :
    supportValuation (R := RelativeIntegers) (K := M)
        compositumDyadicSupport 2 supportedBeta
          ⟨relativeAlphaPrime, relativeAlphaPrime_mem⟩ = 1 := by
  change relativeAlphaPrime.valuationOfNeZeroMod 2 betaSquareclass = 1
  rw [betaSquareclass, fieldSquareclass,
    HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
    relativeAlphaPrime_valuationOfNeZero_beta]
  simp

def dyadicValuationCertificate : DyadicValuationCertificate where
  places := dyadicPlaceEquiv
  alpha_mem := alphaSquareclass_mem
  beta_mem := betaSquareclass_mem
  alpha_at_zero := by
    change supportValuation (R := RelativeIntegers) (K := M)
      compositumDyadicSupport 2 supportedAlpha
        ⟨relativeAlphaPrime, relativeAlphaPrime_mem⟩ = parityOne
    exact supportedAlpha_at_alpha
  alpha_at_one := by
    change supportValuation (R := RelativeIntegers) (K := M)
      compositumDyadicSupport 2 supportedAlpha
        ⟨relativeBetaPrime, relativeBetaPrime_mem⟩ = 1
    exact supportedAlpha_at_beta
  beta_at_zero := by
    change supportValuation (R := RelativeIntegers) (K := M)
      compositumDyadicSupport 2 supportedBeta
        ⟨relativeAlphaPrime, relativeAlphaPrime_mem⟩ = 1
    exact supportedBeta_at_alpha
  beta_at_one := by
    change supportValuation (R := RelativeIntegers) (K := M)
      compositumDyadicSupport 2 supportedBeta
        ⟨relativeBetaPrime, relativeBetaPrime_mem⟩ = parityOne
    exact supportedBeta_at_beta

end

end MazurTorsion.XOneEighteenDyadicValuationCertificate
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D74 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D71 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenDyadicKernelSeparation.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial NumberField

namespace MazurTorsion.XOneEighteenDyadicKernelSeparation

noncomputable section

open MazurTorsion.XOneEighteenDyadicCompletionBridge
open MazurTorsion.XOneEighteenDyadicCubicCertificate
open MazurTorsion.XOneEighteenDyadicGeneratorCertificate
open MazurTorsion.XOneEighteenDyadicGeneratorRingCertificate
open MazurTorsion.XOneEighteenDyadicLocalImage
open MazurTorsion.XOneEighteenGlobalSelmerBridge
open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionIntegralElements
open MazurTorsion.XOneEighteenTwoDivisionIntegralModel
open MazurTorsion.XOneEighteenTwoDivisionSmallDiscriminant
open MazurTorsion.XOneEighteenTwoDivisionSmallPrimes
open MazurTorsion.XOneEighteenTwoDivisionTriadicLift

private def residueBaseReduction16 : ZMod 128 →+* ZMod 16 :=
  ZMod.castHom (by norm_num : 16 ∣ 128) (ZMod 16)

private theorem cubicPolynomial128_map_residueBaseReduction16 :
    cubicPolynomial128.map residueBaseReduction16 = cubicPolynomial16 := by
  norm_num [cubicPolynomial128, cubicPolynomial16, residueBaseReduction16]

def residueReduction16 : CubicResidue128 →+* CubicRing16 :=
  AdjoinRoot.map residueBaseReduction16 cubicPolynomial128 cubicPolynomial16
    (by rw [cubicPolynomial128_map_residueBaseReduction16])

@[simp] theorem residueReduction16_root :
    residueReduction16 (AdjoinRoot.root cubicPolynomial128) = tau16 := by
  exact AdjoinRoot.map_root _ _ _ _

def completionReduction16 : CoefficientCompletionIntegers →+* CubicRing16 :=
  residueReduction16.comp completionReduction

@[simp] theorem completionReduction16_coefficientInteger :
    completionReduction16
        (algebraMap (NumberField.RingOfIntegers Q.K)
          CoefficientCompletionIntegers
          coefficientInteger) = tau16 := by
  rw [completionReduction16, RingHom.comp_apply,
    completionReduction_coefficientInteger, residueReduction16_root]

def localNormalizedRelativePolynomial :
    Polynomial CoefficientCompletionIntegers :=
  normalizedRelativePolynomialInteger.map
    (algebraMap (NumberField.RingOfIntegers Q.K)
      CoefficientCompletionIntegers)

theorem localNormalizedRelativePolynomial_monic :
    localNormalizedRelativePolynomial.Monic :=
  normalizedRelativePolynomialInteger_monic.map _

private theorem localProjectedNormalized_root :
    Polynomial.aeval (localRelativeProjection normalizedElement)
      localNormalizedRelativePolynomial = 0 := by
  letI : IsScalarTower (NumberField.RingOfIntegers Q.K)
      CoefficientCompletionIntegers CoefficientCompletion :=
    IsScalarTower.of_algebraMap_eq' (by rfl)
  calc
    Polynomial.aeval (localRelativeProjection normalizedElement)
        localNormalizedRelativePolynomial =
      Polynomial.aeval (localRelativeProjection normalizedElement)
        normalizedRelativePolynomialInteger := by
          rw [localNormalizedRelativePolynomial,
            Polynomial.aeval_map_algebraMap]
    _ = Polynomial.aeval (localRelativeProjection normalizedElement)
        (normalizedRelativePolynomialInteger.map
          (algebraMap (NumberField.RingOfIntegers Q.K) Q.K)) := by
          rw [Polynomial.aeval_map_algebraMap]
    _ = Polynomial.aeval (localRelativeProjection normalizedElement)
        normalizedRelativePolynomial := by
          rw [normalizedRelativePolynomialInteger_map]
    _ = localRelativeProjection
        (Polynomial.aeval normalizedElement normalizedRelativePolynomial) :=
      Polynomial.aeval_algHom_apply
        localRelativeProjection normalizedElement _
    _ = 0 := by rw [normalizedElement_relative_root, map_zero]

private theorem localProjectedNormalized_isIntegral :
    IsIntegral CoefficientCompletionIntegers
      (localRelativeProjection normalizedElement) :=
  ⟨localNormalizedRelativePolynomial,
    localNormalizedRelativePolynomial_monic,
    localProjectedNormalized_root⟩

private theorem exists_localProjectedNormalizedInteger :
    ∃ z : CoefficientCompletionIntegers,
      algebraMap CoefficientCompletionIntegers CoefficientCompletion z =
        localRelativeProjection normalizedElement :=
  IsIntegrallyClosed.isIntegral_iff.mp localProjectedNormalized_isIntegral

def localProjectedNormalizedInteger : CoefficientCompletionIntegers :=
  Classical.choose exists_localProjectedNormalizedInteger

@[simp] theorem localProjectedNormalizedInteger_coe :
    (localProjectedNormalizedInteger : CoefficientCompletion) =
      localRelativeProjection normalizedElement :=
  Classical.choose_spec exists_localProjectedNormalizedInteger

private theorem localProjectedNormalizedInteger_root :
    Polynomial.aeval localProjectedNormalizedInteger
      localNormalizedRelativePolynomial = 0 := by
  apply (Polynomial.aeval_algebraMap_eq_zero_iff_of_injective
    (R := CoefficientCompletionIntegers)
    (A := CoefficientCompletionIntegers)
    (B := CoefficientCompletion)
    (FaithfulSMul.algebraMap_injective
      CoefficientCompletionIntegers CoefficientCompletion)).mp
  change Polynomial.aeval
    (localProjectedNormalizedInteger : CoefficientCompletion)
      localNormalizedRelativePolynomial = 0
  rw [localProjectedNormalizedInteger_coe]
  exact localProjectedNormalized_root

theorem completionReduction16_localProjectedNormalizedInteger :
    completionReduction16 localProjectedNormalizedInteger =
      fromVec normalizedGenerator := by
  have hEval :
      Polynomial.aeval localProjectedNormalizedInteger
          normalizedRelativePolynomialInteger = 0 := by
    simpa only [localNormalizedRelativePolynomial,
      Polynomial.aeval_map_algebraMap] using
        localProjectedNormalizedInteger_root
  have h := congrArg completionReduction16 hEval
  have hroot :
      (completionReduction16 localProjectedNormalizedInteger) ^ 3 +
          (tau16 ^ 2 - 3) *
            (completionReduction16 localProjectedNormalizedInteger) ^ 2 +
        (-2 * tau16 ^ 2 + tau16 + 4) *
            completionReduction16 localProjectedNormalizedInteger - 1 = 0 := by
    simpa only [normalizedRelativePolynomialInteger, aeval_add, aeval_sub,
      aeval_mul, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_add, map_sub,
      map_mul, map_pow, map_neg, map_zero, map_one, map_ofNat,
      completionReduction16_coefficientInteger] using h
  exact normalizedRelativeCubic_root_eq _ hroot

private def generatorPolynomial : Fin 4 → Polynomial ℤ
  | 0 => h1PolynomialInt
  | 1 => h2PolynomialInt
  | 2 => h3PolynomialInt
  | 3 => h4PolynomialInt

def localProjectedGeneratorInteger (i : Fin 4) :
    CoefficientCompletionIntegers :=
  Polynomial.aeval localProjectedNormalizedInteger
    ((generatorPolynomial i).map
      (algebraMap ℤ CoefficientCompletionIntegers))

private theorem map_aeval_int {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (x : A) (p : Polynomial ℤ) :
    f (Polynomial.aeval x p) = Polynomial.aeval (f x) p := by
  have hA : algebraMap ℤ A = Int.castRingHom A := Subsingleton.elim _ _
  have hB : algebraMap ℤ B = Int.castRingHom B := Subsingleton.elim _ _
  have hcomp : f.comp (Int.castRingHom A) = Int.castRingHom B :=
    Subsingleton.elim _ _
  rw [Polynomial.aeval_def, Polynomial.aeval_def, hA, hB,
    Polynomial.hom_eval₂, hcomp]

private theorem localProjectedInteger_aeval_coe (p : Polynomial ℤ) :
    ((Polynomial.aeval localProjectedNormalizedInteger
        (p.map (algebraMap ℤ CoefficientCompletionIntegers)) :
          CoefficientCompletionIntegers) : CoefficientCompletion) =
      localRelativeProjection (Polynomial.aeval normalizedElement p) := by
  calc
    ((Polynomial.aeval localProjectedNormalizedInteger
        (p.map (algebraMap ℤ CoefficientCompletionIntegers)) :
          CoefficientCompletionIntegers) : CoefficientCompletion) =
      ((Polynomial.aeval localProjectedNormalizedInteger p :
          CoefficientCompletionIntegers) : CoefficientCompletion) := by
        exact congrArg
          (fun x : CoefficientCompletionIntegers ↦
            (x : CoefficientCompletion))
          (Polynomial.aeval_map_algebraMap
            CoefficientCompletionIntegers
            localProjectedNormalizedInteger p)
    _ = Polynomial.aeval
        (localProjectedNormalizedInteger : CoefficientCompletion) p :=
      map_aeval_int
        (algebraMap CoefficientCompletionIntegers CoefficientCompletion)
        localProjectedNormalizedInteger p
    _ = Polynomial.aeval
        (localRelativeProjection normalizedElement) p := by
      rw [localProjectedNormalizedInteger_coe]
    _ = localRelativeProjection
        (Polynomial.aeval normalizedElement p) :=
      (map_aeval_int localRelativeProjection.toRingHom
        normalizedElement p).symm

@[simp] theorem localProjectedGeneratorInteger_coe (i : Fin 4) :
    (localProjectedGeneratorInteger i : CoefficientCompletion) =
      localRelativeProjection
        (match i with
        | 0 => h1
        | 1 => h2
        | 2 => h3
        | 3 => h4) := by
  fin_cases i
  · simpa only [localProjectedGeneratorInteger, generatorPolynomial,
      h1_formula] using localProjectedInteger_aeval_coe h1PolynomialInt
  · simpa only [localProjectedGeneratorInteger, generatorPolynomial,
      h2_formula] using localProjectedInteger_aeval_coe h2PolynomialInt
  · simpa only [localProjectedGeneratorInteger, generatorPolynomial,
      h3_formula] using localProjectedInteger_aeval_coe h3PolynomialInt
  · simpa only [localProjectedGeneratorInteger, generatorPolynomial,
      h4_formula] using localProjectedInteger_aeval_coe h4PolynomialInt

@[simp] theorem completionReduction16_localProjectedGeneratorInteger
    (i : Fin 4) :
    completionReduction16 (localProjectedGeneratorInteger i) =
      fromVec (generator i) := by
  have hmap (p : Polynomial ℤ) :
      completionReduction16
          (Polynomial.aeval localProjectedNormalizedInteger
            (p.map (algebraMap ℤ CoefficientCompletionIntegers))) =
        Polynomial.aeval (fromVec normalizedGenerator) p := by
    calc
      completionReduction16
          (Polynomial.aeval localProjectedNormalizedInteger
            (p.map (algebraMap ℤ CoefficientCompletionIntegers))) =
        completionReduction16
          (Polynomial.aeval localProjectedNormalizedInteger p) := by
            exact congrArg completionReduction16
              (Polynomial.aeval_map_algebraMap
                CoefficientCompletionIntegers
                localProjectedNormalizedInteger p)
      _ = Polynomial.aeval
          (completionReduction16 localProjectedNormalizedInteger) p :=
        map_aeval_int completionReduction16
          localProjectedNormalizedInteger p
      _ = Polynomial.aeval (fromVec normalizedGenerator) p := by
        rw [completionReduction16_localProjectedNormalizedInteger]
  fin_cases i
  · change completionReduction16
      (Polynomial.aeval localProjectedNormalizedInteger
        (h1PolynomialInt.map
          (algebraMap ℤ CoefficientCompletionIntegers))) =
      fromVec XOneEighteenDyadicGeneratorCertificate.firstGenerator
    rw [hmap]
    simpa only [h1PolynomialInt, aeval_add, aeval_sub, aeval_mul,
      aeval_neg, aeval_X_pow, aeval_X, aeval_one, aeval_natCast,
      map_ofNat] using
      fromVec_firstGenerator.symm
  · change completionReduction16
      (Polynomial.aeval localProjectedNormalizedInteger
        (h2PolynomialInt.map
          (algebraMap ℤ CoefficientCompletionIntegers))) =
      fromVec XOneEighteenDyadicGeneratorCertificate.secondGenerator
    rw [hmap]
    simpa only [h2PolynomialInt, aeval_add, aeval_sub, aeval_mul,
      aeval_neg, aeval_X_pow, aeval_X, aeval_one, aeval_natCast,
      map_ofNat] using
      fromVec_secondGenerator.symm
  · change completionReduction16
      (Polynomial.aeval localProjectedNormalizedInteger
        (h3PolynomialInt.map
          (algebraMap ℤ CoefficientCompletionIntegers))) =
      fromVec XOneEighteenDyadicGeneratorCertificate.thirdGenerator
    rw [hmap]
    simpa only [h3PolynomialInt, aeval_add, aeval_sub, aeval_mul,
      aeval_neg, aeval_X_pow, aeval_X, aeval_one, aeval_natCast,
      map_ofNat] using
      fromVec_thirdGenerator.symm
  · change completionReduction16
      (Polynomial.aeval localProjectedNormalizedInteger
        (h4PolynomialInt.map
          (algebraMap ℤ CoefficientCompletionIntegers))) =
      fromVec XOneEighteenDyadicGeneratorCertificate.fourthGenerator
    rw [hmap]
    simpa only [h4PolynomialInt, aeval_add, aeval_sub, aeval_mul,
      aeval_neg, aeval_X_pow, aeval_X, aeval_one, aeval_natCast,
      map_ofNat] using
      fromVec_fourthGenerator.symm

private theorem localProjectedGeneratorInteger_ne_zero (i : Fin 4) :
    (localProjectedGeneratorInteger i : CoefficientCompletion) ≠ 0 := by
  intro hi
  have hiInt : localProjectedGeneratorInteger i = 0 := by
    apply Subtype.ext
    exact hi
  have hred := congrArg completionReduction16 hiInt
  rw [completionReduction16_localProjectedGeneratorInteger, map_zero] at hred
  have hgen : generator i = (0 : Fin 3 → ZMod 16) := by
    apply fromVec.injective
    simpa only [map_zero] using hred
  have hgen_ne : generator i ≠ (0 : Fin 3 → ZMod 16) := by
    rw [generator_eq]
    fin_cases i <;> decide
  exact hgen_ne hgen

private def localProjectedGeneratorUnit (i : Fin 4) :
    CoefficientCompletionˣ :=
  Units.mk0 (localProjectedGeneratorInteger i : CoefficientCompletion)
    (localProjectedGeneratorInteger_ne_zero i)

private theorem localRelativeSquareclassProjection_kernelGenerator
    (i : Fin 4) :
    localRelativeSquareclassProjection (kernelGenerator i) =
      QuotientGroup.mk (localProjectedGeneratorUnit i) := by
  fin_cases i
  · simp only [kernelGenerator, fieldSquareclass,
      localRelativeSquareclassProjection, Units.modPow.map_mk]
    apply congrArg QuotientGroup.mk
    apply Units.ext
    change localRelativeProjection h1 =
      (localProjectedGeneratorInteger 0 : CoefficientCompletion)
    exact (localProjectedGeneratorInteger_coe 0).symm
  · simp only [kernelGenerator, fieldSquareclass,
      localRelativeSquareclassProjection, Units.modPow.map_mk]
    apply congrArg QuotientGroup.mk
    apply Units.ext
    change localRelativeProjection h2 =
      (localProjectedGeneratorInteger 1 : CoefficientCompletion)
    exact (localProjectedGeneratorInteger_coe 1).symm
  · simp only [kernelGenerator, fieldSquareclass,
      localRelativeSquareclassProjection, Units.modPow.map_mk]
    apply congrArg QuotientGroup.mk
    apply Units.ext
    change localRelativeProjection h3 =
      (localProjectedGeneratorInteger 2 : CoefficientCompletion)
    exact (localProjectedGeneratorInteger_coe 2).symm
  · simp only [kernelGenerator, fieldSquareclass,
      localRelativeSquareclassProjection, Units.modPow.map_mk]
    apply congrArg QuotientGroup.mk
    apply Units.ext
    change localRelativeProjection h4 =
      (localProjectedGeneratorInteger 3 : CoefficientCompletion)
    exact (localProjectedGeneratorInteger_coe 3).symm

private def localProjectedRepresentativeInteger (mask : Fin 16) :
    CoefficientCompletionIntegers :=
  (if mask.val.testBit 0 then localProjectedGeneratorInteger 0 else 1) *
  (if mask.val.testBit 1 then localProjectedGeneratorInteger 1 else 1) *
  (if mask.val.testBit 2 then localProjectedGeneratorInteger 2 else 1) *
  (if mask.val.testBit 3 then localProjectedGeneratorInteger 3 else 1)

private def localProjectedRepresentativeUnit (mask : Fin 16) :
    CoefficientCompletionˣ :=
  (if mask.val.testBit 0 then localProjectedGeneratorUnit 0 else 1) *
  (if mask.val.testBit 1 then localProjectedGeneratorUnit 1 else 1) *
  (if mask.val.testBit 2 then localProjectedGeneratorUnit 2 else 1) *
  (if mask.val.testBit 3 then localProjectedGeneratorUnit 3 else 1)

private theorem localProjectedRepresentativeUnit_val (mask : Fin 16) :
    (localProjectedRepresentativeUnit mask : CoefficientCompletion) =
      (localProjectedRepresentativeInteger mask : CoefficientCompletion) := by
  unfold localProjectedRepresentativeUnit localProjectedRepresentativeInteger
  split_ifs <;> rfl

private theorem completionReduction16_localProjectedRepresentativeInteger
    (mask : Fin 16) :
    completionReduction16 (localProjectedRepresentativeInteger mask) =
      fromVec (maskedProduct mask) := by
  unfold localProjectedRepresentativeInteger maskedProduct
  split_ifs <;>
    simp only [map_mul, map_one,
      completionReduction16_localProjectedGeneratorInteger,
      fromVec_mul, fromVec_one, mul_assoc, mul_one, one_mul]

private theorem localRelativeSquareclassProjection_kernelRepresentative
    (mask : Fin 16) :
    localRelativeSquareclassProjection (kernelRepresentative mask) =
      QuotientGroup.mk (localProjectedRepresentativeUnit mask) := by
  unfold kernelRepresentative localProjectedRepresentativeUnit
  split_ifs <;>
    simp only [map_mul, map_one, QuotientGroup.mk_mul, QuotientGroup.mk_one,
      localRelativeSquareclassProjection_kernelGenerator]

private theorem completionReduction16_isSquare_of_field_isSquare
    (x : CoefficientCompletionIntegers)
    (hx : IsSquare (x : CoefficientCompletion)) :
    IsSquare (completionReduction16 x) := by
  obtain ⟨z, hz⟩ := hx
  have hzIntegral : IsIntegral CoefficientCompletionIntegers z := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    rw [pow_two, ← hz]
    exact isIntegral_algebraMap
  obtain ⟨zInt, hzInt⟩ :=
    IsIntegrallyClosed.isIntegral_iff.mp hzIntegral
  refine ⟨completionReduction16 zInt, ?_⟩
  rw [← map_mul]
  apply congrArg completionReduction16
  apply Subtype.ext
  have hzInt' : (zInt : CoefficientCompletion) = z := hzInt
  change (x : CoefficientCompletion) =
    (zInt : CoefficientCompletion) * zInt
  exact hz.trans (congrArg₂ (· * ·) hzInt'.symm hzInt'.symm)

private theorem exists_nonzeroMask_index {mask : Fin 16} (hmask : mask ≠ 0) :
    ∃ i : Fin 15, nonzeroMask i = mask := by
  have hval : mask.val ≠ 0 := by
    intro hzero
    apply hmask
    exact Fin.ext hzero
  let i : Fin 15 := ⟨mask.val - 1, by omega⟩
  refine ⟨i, Fin.ext ?_⟩
  simp only [nonzeroMask, i]
  omega

theorem localRelativeSquareclassProjection_kernelRepresentative_eq_one_iff
    (mask : Fin 16) :
    localRelativeSquareclassProjection (kernelRepresentative mask) = 1 ↔
      mask = 0 := by
  constructor
  · intro hlocal
    rw [localRelativeSquareclassProjection_kernelRepresentative,
      Units.modPow.mk_eq_one_iff_isSquare] at hlocal
    have hfield :
        IsSquare
          (localProjectedRepresentativeInteger mask : CoefficientCompletion) := by
      simpa only [localProjectedRepresentativeUnit_val] using hlocal
    have hred := completionReduction16_isSquare_of_field_isSquare
      (localProjectedRepresentativeInteger mask) hfield
    rw [completionReduction16_localProjectedRepresentativeInteger] at hred
    by_contra hmask
    obtain ⟨i, hi⟩ := exists_nonzeroMask_index hmask
    rw [← hi] at hred
    exact fromVec_maskedProduct_nonsquare i hred
  · rintro rfl
    rw [kernelRepresentative_zero, map_one]

private def maskXor (a b : Fin 16) : Fin 16 :=
  ⟨a.val ^^^ b.val, by
    have ha : a.val < 2 ^ 4 := by omega
    have hb : b.val < 2 ^ 4 := by omega
    simpa using Nat.xor_lt_two_pow ha hb⟩

private theorem maskXor_eq_zero_iff (a b : Fin 16) :
    maskXor a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hval := congrArg (fun z : Fin 16 ↦ z.val) h
    change a.val ^^^ b.val = 0 at hval
    apply Fin.ext
    calc
      a.val = (a.val ^^^ b.val) ^^^ b.val :=
        (Nat.xor_xor_cancel_right _ _).symm
      _ = 0 ^^^ b.val := by rw [hval]
      _ = b.val := Nat.zero_xor _
  · intro hab
    subst b
    apply Fin.ext
    change a.val ^^^ a.val = 0
    exact Nat.xor_self _

private theorem kernelRepresentative_mul_eq_xor :
    ∀ a b : Fin 16,
      kernelRepresentative a * kernelRepresentative b =
        kernelRepresentative (maskXor a b) := by
  intro a b
  have hsq (x : Units.modPow M 2) : x * x = 1 := by
    simpa only [pow_two] using
      (Units.modPow.pow_eq_one (n := 2) x)
  have hselect (g : Units.modPow M 2) (u v : Bool) :
      (if u then g else 1) * (if v then g else 1) =
        (if u ^^ v then g else 1) := by
    cases u <;> cases v <;> simp [hsq]
  let factor (mask : Fin 16) (i : Fin 4) : Units.modPow M 2 :=
    if mask.val.testBit i.val then kernelGenerator i else 1
  have hfactor (i : Fin 4) :
      factor a i * factor b i = factor (maskXor a b) i := by
    simpa only [factor, maskXor, Nat.testBit_xor] using
      hselect (kernelGenerator i)
        (a.val.testBit i.val) (b.val.testBit i.val)
  change
    (factor a 0 * factor a 1 * factor a 2 * factor a 3) *
        (factor b 0 * factor b 1 * factor b 2 * factor b 3) =
      factor (maskXor a b) 0 * factor (maskXor a b) 1 *
        factor (maskXor a b) 2 * factor (maskXor a b) 3
  calc
    _ = (factor a 0 * factor b 0) *
        (factor a 1 * factor b 1) *
        (factor a 2 * factor b 2) *
        (factor a 3 * factor b 3) := by ac_rfl
    _ = _ := by rw [hfactor 0, hfactor 1, hfactor 2, hfactor 3]

theorem kernelRepresentative_injective :
    Function.Injective kernelRepresentative := by
  intro a b hab
  have hxor : kernelRepresentative (maskXor a b) = 1 := by
    rw [← kernelRepresentative_mul_eq_xor]
    rw [hab]
    simpa only [pow_two] using
      (Units.modPow.pow_eq_one (n := 2) (kernelRepresentative b))
  have hlocal :
      localRelativeSquareclassProjection
          (kernelRepresentative (maskXor a b)) = 1 := by
    rw [hxor, map_one]
  have hzero :=
    (localRelativeSquareclassProjection_kernelRepresentative_eq_one_iff
      (maskXor a b)).mp hlocal
  exact (maskXor_eq_zero_iff a b).mp hzero

end

end MazurTorsion.XOneEighteenDyadicKernelSeparation
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D71 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D75 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenKernelGeneratorSupport.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open IsDedekindDomain NumberField Polynomial

namespace MazurTorsion.XOneEighteenKernelGeneratorSupport

noncomputable section

open MazurTorsion.XOneEighteenCoefficientDyadicSelmer
open MazurTorsion.XOneEighteenGlobalSelmerBridge
open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionIntegralElements
open MazurTorsion.XOneEighteenTwoDivisionIntegralModel
open MazurTorsion.XOneEighteenTwoDivisionSmallDiscriminant

abbrev K := MazurTorsion.XOneEighteenGlobalSelmerBridge.K

private def h1InversePolynomialInt : Polynomial ℤ :=
  X ^ 8 - 4 * X ^ 7 + 4 * X ^ 6 + 3 * X ^ 5 -
    6 * X ^ 4 - 2 * X ^ 3 + 4 * X ^ 2 + X

private def h1BezoutPolynomialInt : Polynomial ℤ :=
  X ^ 7 - 4 * X ^ 6 + 4 * X ^ 5 + 4 * X ^ 4 -
    10 * X ^ 3 + 3 * X ^ 2 + 3 * X - 1

private theorem h1_bezout_identity :
    h1PolynomialInt * h1InversePolynomialInt +
        h1BezoutPolynomialInt * normalizedPolynomialInt = 1 := by
  simp only [h1PolynomialInt, h1InversePolynomialInt,
    h1BezoutPolynomialInt, normalizedPolynomialInt]
  ring

private def h2InversePolynomialInt : Polynomial ℤ :=
  X ^ 7 - 4 * X ^ 6 + 4 * X ^ 5 + 3 * X ^ 4 -
    6 * X ^ 3 - 2 * X ^ 2 + 4 * X + 1

private def h2BezoutPolynomialInt : Polynomial ℤ :=
  X ^ 4 - 4 * X ^ 3 + 5 * X ^ 2 - X - 2

private theorem h2_bezout_identity :
    h2PolynomialInt * h2InversePolynomialInt +
        h2BezoutPolynomialInt * normalizedPolynomialInt = 1 := by
  simp only [h2PolynomialInt, h2InversePolynomialInt,
    h2BezoutPolynomialInt, normalizedPolynomialInt]
  ring

private def h3InversePolynomialInt : Polynomial ℤ :=
  6 * X ^ 8 - 22 * X ^ 7 + 14 * X ^ 6 + 35 * X ^ 5 -
    43 * X ^ 4 - 27 * X ^ 3 + 38 * X ^ 2 + 11 * X - 8

private def h3BezoutPolynomialInt : Polynomial ℤ :=
  6 * X ^ 7 - 28 * X ^ 6 + 42 * X ^ 5 - X ^ 4 -
    64 * X ^ 3 + 45 * X ^ 2 + 20 * X - 34

private theorem h3_bezout_identity :
    h3PolynomialInt * h3InversePolynomialInt +
        h3BezoutPolynomialInt * normalizedPolynomialInt = 2 := by
  simp only [h3PolynomialInt, h3InversePolynomialInt,
    h3BezoutPolynomialInt, normalizedPolynomialInt]
  ring

private def h4InversePolynomialInt : Polynomial ℤ :=
  7 * X ^ 8 - 25 * X ^ 7 + 14 * X ^ 6 + 42 * X ^ 5 -
    46 * X ^ 4 - 37 * X ^ 3 + 44 * X ^ 2 + 16 * X - 10

private def h4BezoutPolynomialInt : Polynomial ℤ :=
  7 * X ^ 5 - 25 * X ^ 4 + 21 * X ^ 3 + 10 * X ^ 2 -
    14 * X - 12

private theorem h4_bezout_identity :
    h4PolynomialInt * h4InversePolynomialInt +
        h4BezoutPolynomialInt * normalizedPolynomialInt = 2 := by
  simp only [h4PolynomialInt, h4InversePolynomialInt,
    h4BezoutPolynomialInt, normalizedPolynomialInt]
  ring

private def normalizedAbsoluteInteger : 𝓞 M :=
  ⟨normalizedElement, normalizedElement_isIntegral_int⟩

private def normalizedRelativeInteger : RelativeIntegers :=
  relativeIntegersEquiv.symm normalizedAbsoluteInteger

private theorem normalizedRelativeInteger_algebraMap :
    algebraMap RelativeIntegers M normalizedRelativeInteger =
      normalizedElement := by
  rw [← IsIntegralClosure.algebraMap_equiv
    (𝓞 K) RelativeIntegers M (𝓞 M) normalizedRelativeInteger]
  change algebraMap (𝓞 M) M
      (relativeIntegersEquiv normalizedRelativeInteger) = normalizedElement
  rw [normalizedRelativeInteger,
    relativeIntegersEquiv.apply_symm_apply]
  rfl

private theorem normalizedRelativeInteger_aeval :
    Polynomial.aeval normalizedRelativeInteger normalizedPolynomialInt = 0 := by
  apply IsIntegralClosure.algebraMap_injective RelativeIntegers (𝓞 K) M
  change (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      (Polynomial.aeval normalizedRelativeInteger
        normalizedPolynomialInt) = 0
  rw [← Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      normalizedRelativeInteger normalizedPolynomialInt]
  simpa only [IsScalarTower.toAlgHom_apply,
    normalizedRelativeInteger_algebraMap, map_zero] using
      normalizedPolynomialInt_aeval

private def h1RelativeInteger : RelativeIntegers :=
  Polynomial.aeval normalizedRelativeInteger h1PolynomialInt

private def h2RelativeInteger : RelativeIntegers :=
  Polynomial.aeval normalizedRelativeInteger h2PolynomialInt

private def h3RelativeInteger : RelativeIntegers :=
  Polynomial.aeval normalizedRelativeInteger h3PolynomialInt

private def h4RelativeInteger : RelativeIntegers :=
  Polynomial.aeval normalizedRelativeInteger h4PolynomialInt

private def h1InverseRelativeInteger : RelativeIntegers :=
  Polynomial.aeval normalizedRelativeInteger h1InversePolynomialInt

private def h2InverseRelativeInteger : RelativeIntegers :=
  Polynomial.aeval normalizedRelativeInteger h2InversePolynomialInt

private def h3InverseRelativeInteger : RelativeIntegers :=
  Polynomial.aeval normalizedRelativeInteger h3InversePolynomialInt

private def h4InverseRelativeInteger : RelativeIntegers :=
  Polynomial.aeval normalizedRelativeInteger h4InversePolynomialInt

private theorem h1RelativeInteger_algebraMap :
    algebraMap RelativeIntegers M h1RelativeInteger = h1 := by
  change (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      (Polynomial.aeval normalizedRelativeInteger h1PolynomialInt) = h1
  rw [← Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      normalizedRelativeInteger h1PolynomialInt]
  simpa only [IsScalarTower.toAlgHom_apply,
    normalizedRelativeInteger_algebraMap] using h1_formula.symm

private theorem h2RelativeInteger_algebraMap :
    algebraMap RelativeIntegers M h2RelativeInteger = h2 := by
  change (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      (Polynomial.aeval normalizedRelativeInteger h2PolynomialInt) = h2
  rw [← Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      normalizedRelativeInteger h2PolynomialInt]
  simpa only [IsScalarTower.toAlgHom_apply,
    normalizedRelativeInteger_algebraMap] using h2_formula.symm

private theorem h3RelativeInteger_algebraMap :
    algebraMap RelativeIntegers M h3RelativeInteger = h3 := by
  change (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      (Polynomial.aeval normalizedRelativeInteger h3PolynomialInt) = h3
  rw [← Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      normalizedRelativeInteger h3PolynomialInt]
  simpa only [IsScalarTower.toAlgHom_apply,
    normalizedRelativeInteger_algebraMap] using h3_formula.symm

private theorem h4RelativeInteger_algebraMap :
    algebraMap RelativeIntegers M h4RelativeInteger = h4 := by
  change (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      (Polynomial.aeval normalizedRelativeInteger h4PolynomialInt) = h4
  rw [← Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom ℤ RelativeIntegers M)
      normalizedRelativeInteger h4PolynomialInt]
  simpa only [IsScalarTower.toAlgHom_apply,
    normalizedRelativeInteger_algebraMap] using h4_formula.symm

private theorem h1RelativeInteger_mul_inverse :
    h1RelativeInteger * h1InverseRelativeInteger = 1 := by
  have h := congrArg (Polynomial.aeval normalizedRelativeInteger)
    h1_bezout_identity
  simpa only [map_add, map_mul, map_one,
    normalizedRelativeInteger_aeval, mul_zero, add_zero,
    h1RelativeInteger, h1InverseRelativeInteger] using h

private theorem h2RelativeInteger_mul_inverse :
    h2RelativeInteger * h2InverseRelativeInteger = 1 := by
  have h := congrArg (Polynomial.aeval normalizedRelativeInteger)
    h2_bezout_identity
  simpa only [map_add, map_mul, map_one,
    normalizedRelativeInteger_aeval, mul_zero, add_zero,
    h2RelativeInteger, h2InverseRelativeInteger] using h

private theorem h3RelativeInteger_mul_inverse :
    h3RelativeInteger * h3InverseRelativeInteger = 2 := by
  have h := congrArg (Polynomial.aeval normalizedRelativeInteger)
    h3_bezout_identity
  simpa only [map_add, map_mul, map_ofNat,
    normalizedRelativeInteger_aeval, mul_zero, add_zero,
    h3RelativeInteger, h3InverseRelativeInteger] using h

private theorem h4RelativeInteger_mul_inverse :
    h4RelativeInteger * h4InverseRelativeInteger = 2 := by
  have h := congrArg (Polynomial.aeval normalizedRelativeInteger)
    h4_bezout_identity
  simpa only [map_add, map_mul, map_ofNat,
    normalizedRelativeInteger_aeval, mul_zero, add_zero,
    h4RelativeInteger, h4InverseRelativeInteger] using h

private theorem h1_mul_inverse :
    h1 * algebraMap RelativeIntegers M h1InverseRelativeInteger = 1 := by
  rw [← h1RelativeInteger_algebraMap]
  simpa only [map_mul, map_one] using
    congrArg (algebraMap RelativeIntegers M)
      h1RelativeInteger_mul_inverse

private theorem h2_mul_inverse :
    h2 * algebraMap RelativeIntegers M h2InverseRelativeInteger = 1 := by
  rw [← h2RelativeInteger_algebraMap]
  simpa only [map_mul, map_one] using
    congrArg (algebraMap RelativeIntegers M)
      h2RelativeInteger_mul_inverse

private theorem h3_mul_inverse :
    h3 * algebraMap RelativeIntegers M h3InverseRelativeInteger = 2 := by
  rw [← h3RelativeInteger_algebraMap]
  simpa only [map_mul, map_ofNat] using
    congrArg (algebraMap RelativeIntegers M)
      h3RelativeInteger_mul_inverse

private theorem h4_mul_inverse :
    h4 * algebraMap RelativeIntegers M h4InverseRelativeInteger = 2 := by
  rw [← h4RelativeInteger_algebraMap]
  simpa only [map_mul, map_ofNat] using
    congrArg (algebraMap RelativeIntegers M)
      h4RelativeInteger_mul_inverse

private theorem valuation_two_eq_one
    (w : HeightOneSpectrum RelativeIntegers)
    (hw : w ∉ compositumDyadicSupport) :
    w.valuation M (2 : M) = 1 := by
  have hv : w.under (𝓞 K) ∉ coefficientDyadicSupport := by
    intro hv
    apply hw
    exact (HeightOneSpectrum.mem_primesAbove_iff
      (𝓞 K) RelativeIntegers coefficientDyadicSupport w).mpr hv
  have hbase : (w.under (𝓞 K)).valuation K (2 : K) = 1 := by
    simpa only [coefficientDyadicSupport, Set.mem_setOf_eq,
      not_not] using hv
  have hlies := HeightOneSpectrum.valuation_liesOver M
    (w.under (𝓞 K)) w (2 : K)
  rw [hbase, one_pow] at hlies
  simpa only [map_ofNat] using hlies.symm

private theorem valuation_h1_eq_one
    (w : HeightOneSpectrum RelativeIntegers) :
    w.valuation M h1 = 1 := by
  have hrel :
      w.valuation M (algebraMap RelativeIntegers M h1RelativeInteger) = 1 := by
    apply (w.valuation M).eq_one_of_mul_eq_one
    · exact w.valuation_le_one (K := M) h1RelativeInteger
    · exact w.valuation_le_one (K := M) h1InverseRelativeInteger
    · have hprod := congrArg (algebraMap RelativeIntegers M)
        h1RelativeInteger_mul_inverse
      have hval := congrArg (w.valuation M) hprod
      simpa only [map_mul, map_one] using hval
  rw [h1RelativeInteger_algebraMap] at hrel
  exact hrel

private theorem valuation_h2_eq_one
    (w : HeightOneSpectrum RelativeIntegers) :
    w.valuation M h2 = 1 := by
  have hrel :
      w.valuation M (algebraMap RelativeIntegers M h2RelativeInteger) = 1 := by
    apply (w.valuation M).eq_one_of_mul_eq_one
    · exact w.valuation_le_one (K := M) h2RelativeInteger
    · exact w.valuation_le_one (K := M) h2InverseRelativeInteger
    · have hprod := congrArg (algebraMap RelativeIntegers M)
        h2RelativeInteger_mul_inverse
      have hval := congrArg (w.valuation M) hprod
      simpa only [map_mul, map_one] using hval
  rw [h2RelativeInteger_algebraMap] at hrel
  exact hrel

private theorem valuation_h3_eq_one
    (w : HeightOneSpectrum RelativeIntegers)
    (hw : w ∉ compositumDyadicSupport) :
    w.valuation M h3 = 1 := by
  have hrel :
      w.valuation M (algebraMap RelativeIntegers M h3RelativeInteger) = 1 := by
    apply (w.valuation M).eq_one_of_mul_eq_one
    · exact w.valuation_le_one (K := M) h3RelativeInteger
    · exact w.valuation_le_one (K := M) h3InverseRelativeInteger
    · have hprod := congrArg (algebraMap RelativeIntegers M)
        h3RelativeInteger_mul_inverse
      have hval := congrArg (w.valuation M) hprod
      exact hval.trans (valuation_two_eq_one w hw)
  rw [h3RelativeInteger_algebraMap] at hrel
  exact hrel

private theorem valuation_h4_eq_one
    (w : HeightOneSpectrum RelativeIntegers)
    (hw : w ∉ compositumDyadicSupport) :
    w.valuation M h4 = 1 := by
  have hrel :
      w.valuation M (algebraMap RelativeIntegers M h4RelativeInteger) = 1 := by
    apply (w.valuation M).eq_one_of_mul_eq_one
    · exact w.valuation_le_one (K := M) h4RelativeInteger
    · exact w.valuation_le_one (K := M) h4InverseRelativeInteger
    · have hprod := congrArg (algebraMap RelativeIntegers M)
        h4RelativeInteger_mul_inverse
      have hval := congrArg (w.valuation M) hprod
      exact hval.trans (valuation_two_eq_one w hw)
  rw [h4RelativeInteger_algebraMap] at hrel
  exact hrel

private theorem fieldSquareclass_mem_of_valuation_eq_one
    (x : M) (hx : x ≠ 0)
    (hval : ∀ w : HeightOneSpectrum RelativeIntegers,
      w ∉ compositumDyadicSupport → w.valuation M x = 1) :
    fieldSquareclass x hx ∈ DyadicSelmerM := by
  intro w hw
  rw [fieldSquareclass,
    HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
  have hv : w.valuationOfNeZero (Units.mk0 x hx) = 1 := by
    rw [w.valuationOfNeZero_eq_iff]
    simpa only [Units.val_mk0, WithZero.coe_one] using hval w hw
  rw [hv]
  simp

private theorem support_h1_ne_zero : h1 ≠ 0 := by
  intro hz
  have h := h1_mul_inverse
  rw [hz, zero_mul] at h
  norm_num at h

private theorem support_h2_ne_zero : h2 ≠ 0 := by
  intro hz
  have h := h2_mul_inverse
  rw [hz, zero_mul] at h
  norm_num at h

private theorem support_h3_ne_zero : h3 ≠ 0 := by
  intro hz
  have h := h3_mul_inverse
  rw [hz, zero_mul] at h
  norm_num at h

private theorem support_h4_ne_zero : h4 ≠ 0 := by
  intro hz
  have h := h4_mul_inverse
  rw [hz, zero_mul] at h
  norm_num at h

theorem kernelGenerator_mem_dyadicSelmer (i : Fin 4) :
    kernelGenerator i ∈ DyadicSelmerM := by
  fin_cases i
  · simpa only [kernelGenerator] using
      fieldSquareclass_mem_of_valuation_eq_one h1 support_h1_ne_zero
        (fun w _ ↦ valuation_h1_eq_one w)
  · simpa only [kernelGenerator] using
      fieldSquareclass_mem_of_valuation_eq_one h2 support_h2_ne_zero
        (fun w _ ↦ valuation_h2_eq_one w)
  · simpa only [kernelGenerator] using
      fieldSquareclass_mem_of_valuation_eq_one h3 support_h3_ne_zero
        valuation_h3_eq_one
  · simpa only [kernelGenerator] using
      fieldSquareclass_mem_of_valuation_eq_one h4 support_h4_ne_zero
        valuation_h4_eq_one

theorem kernelGeneratorSupportCertificate :
    KernelGeneratorSupportCertificate :=
  ⟨kernelGenerator_mem_dyadicSelmer⟩

end

end MazurTorsion.XOneEighteenKernelGeneratorSupport
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D75 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D72 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenGlobalKernelEquivalence.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

namespace MazurTorsion.XOneEighteenGlobalKernelEquivalence

noncomputable section

open MazurTorsion.XOneEighteenGlobalSelmerBridge
open MazurTorsion.XOneEighteenMinimalTwoDescentModel
open MazurTorsion.XOneEighteenTwoDivisionArithmetic

private def descentDyadicSupportedHom :
    descentDyadicNormKernel →* DyadicSelmerM :=
  (minimalDescentSquareclassEquiv.toMonoidHom.comp
      descentDyadicNormKernel.subtype).codRestrict
    DyadicSelmerM fun x ↦ x.property.1

def descentDyadicNormKernelHom :
    descentDyadicNormKernel →* fullDyadicRelativeNorm.ker :=
  descentDyadicSupportedHom.codRestrict fullDyadicRelativeNorm.ker fun x ↦ by
    change relativeNormSquareclasses
      (minimalDescentSquareclassEquiv
        (x : minimalDescentCurve.toAffine.M)) = 1
    rw [relativeNorm_minimalDescentSquareclassEquiv]
    exact x.property.2

@[simp] theorem descentDyadicNormKernelHom_coe
    (x : descentDyadicNormKernel) :
    (((descentDyadicNormKernelHom x : fullDyadicRelativeNorm.ker) :
        DyadicSelmerM) : Units.modPow M 2) =
      minimalDescentSquareclassEquiv x :=
  rfl

private theorem symm_mem_descentDyadicNormKernel
    (y : fullDyadicRelativeNorm.ker) :
    minimalDescentSquareclassEquiv.symm
        ((y.1 : DyadicSelmerM) : Units.modPow M 2) ∈
      descentDyadicNormKernel := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · apply Subgroup.mem_comap.mpr
    change minimalDescentSquareclassEquiv
      (minimalDescentSquareclassEquiv.symm
        ((y.1 : DyadicSelmerM) : Units.modPow M 2)) ∈ DyadicSelmerM
    rw [minimalDescentSquareclassEquiv.apply_symm_apply]
    exact y.1.property
  · apply MonoidHom.mem_ker.mpr
    rw [← relativeNorm_minimalDescentSquareclassEquiv,
      minimalDescentSquareclassEquiv.apply_symm_apply]
    have hy := MonoidHom.mem_ker.mp y.property
    change relativeNormSquareclasses
      ((y.1 : DyadicSelmerM) : Units.modPow M 2) = 1 at hy
    exact hy

theorem descentDyadicNormKernelHom_bijective :
    Function.Bijective descentDyadicNormKernelHom := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply minimalDescentSquareclassEquiv.injective
    have h := congrArg
      (fun z : fullDyadicRelativeNorm.ker ↦
        ((z.1 : DyadicSelmerM) : Units.modPow M 2)) hxy
    simpa only [descentDyadicNormKernelHom_coe] using h
  · intro y
    let x : descentDyadicNormKernel :=
      ⟨minimalDescentSquareclassEquiv.symm
        ((y.1 : DyadicSelmerM) : Units.modPow M 2),
          symm_mem_descentDyadicNormKernel y⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    calc
      (((descentDyadicNormKernelHom x : fullDyadicRelativeNorm.ker) :
          DyadicSelmerM) : Units.modPow M 2) =
          minimalDescentSquareclassEquiv x :=
        descentDyadicNormKernelHom_coe x
      _ = minimalDescentSquareclassEquiv
          (minimalDescentSquareclassEquiv.symm
            ((y.1 : DyadicSelmerM) : Units.modPow M 2)) := rfl
      _ = ((y.1 : DyadicSelmerM) : Units.modPow M 2) :=
        minimalDescentSquareclassEquiv.apply_symm_apply _

end

end MazurTorsion.XOneEighteenGlobalKernelEquivalence
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D72 === -/
