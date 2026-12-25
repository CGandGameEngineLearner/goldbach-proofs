import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U32
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U38
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U40
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U52

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzB24.
-/
/-! Auto-packed deduplicated Mazur modules from goldbach-proofs origin/main (Apache-2.0, Vilin97/MazurTheorem & Michael Stoll). -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D67 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenCoefficientFieldArithmetic.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Module NumberField NumberField.InfinitePlace Polynomial

namespace MazurTorsion.XOneEighteenCoefficientFieldArithmetic

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionSmallPrimes
open MazurTorsion.XOneEighteenTwoDivisionPrincipalSmallPrimes

abbrev K := MazurTorsion.XOneEighteenRealCubicQuotient.K

theorem finrank_K_over_rat : Module.finrank ℚ K = 3 := by
  rw [coefficientPowerBasis.finrank, coefficientPowerBasis_dim]

private def coefficientDiscriminantBasis : Basis (Fin 3) ℚ K :=
  coefficientPowerBasis.basis.reindex (finCongr coefficientPowerBasis_dim)

private theorem coefficientDiscriminantBasis_discriminant :
    Algebra.discr ℚ coefficientDiscriminantBasis = 81 := by
  rw [coefficientDiscriminantBasis, Basis.coe_reindex,
    Algebra.discr_reindex, coefficientPowerBasis_discriminant]

private theorem coefficientDiscriminantBasis_isIntegral (i : Fin 3) :
    IsIntegral ℤ (coefficientDiscriminantBasis i) := by
  rw [coefficientDiscriminantBasis, Basis.reindex_apply,
    coefficientPowerBasis.basis_eq_pow]
  change IsIntegral ℤ
    (MazurTorsion.XOneEighteenRealCubicQuotient.tau ^
      ((finCongr coefficientPowerBasis_dim).symm i : ℕ))
  exact coefficientInteger.isIntegral_coe.pow _

private def reindexedIntegralBasis : Basis (Fin 3) ℚ K :=
  (integralBasis K).reindex
    ((integralBasis K).indexEquiv coefficientDiscriminantBasis)

private theorem reindexedIntegralBasis_discriminant :
    Algebra.discr ℚ reindexedIntegralBasis =
      (NumberField.discr K : ℚ) := by
  simp only [reindexedIntegralBasis, Basis.coe_reindex,
    Algebra.discr_reindex, NumberField.coe_discr]

private theorem changeMatrix_entry_isIntegral (i j : Fin 3) :
    IsIntegral ℤ
      (reindexedIntegralBasis.toMatrix coefficientDiscriminantBasis i j) := by
  let x : NumberField.RingOfIntegers K :=
    ⟨coefficientDiscriminantBasis j,
      coefficientDiscriminantBasis_isIntegral j⟩
  let e := (integralBasis K).indexEquiv coefficientDiscriminantBasis
  have hrepr := NumberField.integralBasis_repr_apply (K := K) x (e.symm i)
  rw [Basis.toMatrix_apply]
  change IsIntegral ℤ (reindexedIntegralBasis.repr (x : K) i)
  rw [show reindexedIntegralBasis.repr (x : K) i =
      (integralBasis K).repr (x : K) (e.symm i) by
    simp only [reindexedIntegralBasis, Basis.repr_reindex_apply]
    rfl]
  rw [hrepr]
  exact isIntegral_algebraMap

private theorem coefficient_discriminant_factorization :
    ∃ z : ℤ, (81 : ℤ) = z ^ 2 * NumberField.discr K := by
  have hchange :
      Algebra.discr ℚ coefficientDiscriminantBasis =
        (reindexedIntegralBasis.toMatrix coefficientDiscriminantBasis).det ^ 2 *
          Algebra.discr ℚ reindexedIntegralBasis := by
    nth_rw 1 [← reindexedIntegralBasis.toMatrix_map_vecMul
      coefficientDiscriminantBasis]
    rw [Algebra.discr_of_matrix_vecMul]
  rw [coefficientDiscriminantBasis_discriminant,
    reindexedIntegralBasis_discriminant] at hchange
  have hdet : IsIntegral ℤ
      (reindexedIntegralBasis.toMatrix coefficientDiscriminantBasis).det :=
    IsIntegral.det changeMatrix_entry_isIntegral
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdet
  rw [← hz] at hchange
  refine ⟨z, ?_⟩
  apply Rat.intCast_inj.mp
  norm_num
  exact hchange

theorem field_discriminant_natAbs_le :
    (NumberField.discr K).natAbs ≤ 81 := by
  obtain ⟨z, hz⟩ := coefficient_discriminant_factorization
  have hdvd : NumberField.discr K ∣ (81 : ℤ) :=
    ⟨z ^ 2, by rw [hz]; ring⟩
  exact Int.natAbs_le_of_dvd_ne_zero hdvd (by norm_num)

theorem field_discriminant_pos : 0 < NumberField.discr K := by
  obtain ⟨z, hz⟩ := coefficient_discriminant_factorization
  have hz0 : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz
    norm_num at hz
  nlinarith [sq_pos_of_ne_zero hz0]

theorem nrComplexPlaces_eq_zero : nrComplexPlaces K = 0 := by
  have hsign := NumberField.sign_discr K
  rw [Int.sign_eq_one_of_pos field_discriminant_pos] at hsign
  have heven : Even (nrComplexPlaces K) :=
    (neg_one_pow_eq_one_iff_even (R := ℤ) (by norm_num)).mp hsign.symm
  have hsignature := card_add_two_mul_card_eq_rank K
  rw [finrank_K_over_rat] at hsignature
  obtain ⟨n, hn⟩ := heven
  omega

theorem nrRealPlaces_eq_three : nrRealPlaces K = 3 := by
  have hsignature := card_add_two_mul_card_eq_rank K
  rw [finrank_K_over_rat, nrComplexPlaces_eq_zero] at hsignature
  omega

def minkowskiBound : ℝ :=
  (4 / Real.pi) ^ nrComplexPlaces K *
    (Nat.factorial (Module.finrank ℚ K) /
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        Real.sqrt |NumberField.discr K|)

private theorem abs_discr_cast_le :
    (((|NumberField.discr K| : ℤ) : ℝ)) ≤ 81 := by
  have hInt : |NumberField.discr K| ≤ (81 : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast field_discriminant_natAbs_le
  exact_mod_cast hInt

private theorem sqrt_abs_discr_le_nine :
    Real.sqrt (((|NumberField.discr K| : ℤ) : ℝ)) ≤ 9 := by
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · nlinarith [abs_discr_cast_le]

theorem minkowskiBound_le_two : minkowskiBound ≤ 2 := by
  rw [minkowskiBound, nrComplexPlaces_eq_zero, finrank_K_over_rat]
  norm_num [Nat.factorial]
  rw [← Int.cast_abs]
  nlinarith [sqrt_abs_discr_le_nine]

theorem coefficientRingOfIntegers_isPrincipal :
    IsPrincipalIdealRing (𝓞 K) := by
  apply
    RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hpRange hpPrime P hP hpow
  have hfloor :
      ⌊(4 / Real.pi) ^ nrComplexPlaces K *
          (Nat.factorial (Module.finrank ℚ K) /
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
              Real.sqrt |NumberField.discr K|)⌋₊ ≤ 2 := by
    change ⌊minkowskiBound⌋₊ ≤ 2
    exact Nat.floor_le_of_le minkowskiBound_le_two
  have hpLe : p ≤ 2 := (Finset.mem_Icc.mp hpRange).2.trans hfloor
  have hpTwo : p = 2 := by
    have hpGe : 2 ≤ p := hpPrime.two_le
    omega
  subst p
  have hinertia : P.inertiaDeg ℤ = 3 :=
    coefficient_inertiaDeg_eq_three_at_two P hP
  rw [hinertia] at hpow
  norm_num at hpow
  omega

theorem natCard_coefficientUnitsModSq :
    Nat.card (Units.modPow (𝓞 K) 2) = 8 :=
  MazurTorsion.XOneEighteenDescent.natCard_unitsModSq_of_degree_three_of_nrRealPlaces_eq_three
    K finrank_K_over_rat nrRealPlaces_eq_three

end

end MazurTorsion.XOneEighteenCoefficientFieldArithmetic
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D67 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D58 === -/
section
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionTriadicPrime.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module NumberField

namespace MazurTorsion.XOneEighteenTwoDivisionTriadicPrime

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionClassNumber
open MazurTorsion.XOneEighteenTwoDivisionSmallDiscriminant
open MazurTorsion.XOneEighteenTwoDivisionIntegralModel
open MazurTorsion.XOneEighteenTwoDivisionIntegralElements
open MazurTorsion.XOneEighteenTwoDivisionSmallPrimes
open MazurTorsion.XOneEighteenTwoDivisionPrincipalSmallPrimes
open NumberField Ideal RingOfIntegers UniqueFactorizationMonoid

def coefficientTriadicUniformizer : NumberField.RingOfIntegers Q.K :=
  coefficientInteger - 1

private def coefficientTriadicUnit : NumberField.RingOfIntegers Q.K :=
  2 * coefficientInteger - coefficientInteger ^ 2

private def coefficientTriadicUnitInverse : NumberField.RingOfIntegers Q.K :=
  coefficientInteger ^ 2 + coefficientInteger - 1

private theorem coefficientTriadicUnit_mul_inverse :
    coefficientTriadicUnit * coefficientTriadicUnitInverse = 1 := by
  apply RingOfIntegers.coe_injective
  change (2 * Q.tau - Q.tau ^ 2) *
      (Q.tau ^ 2 + Q.tau - 1) = 1
  linear_combination (1 - Q.tau) * Q.tau_cubic

private theorem coefficientTriadicUnit_isUnit :
    IsUnit coefficientTriadicUnit := by
  exact ⟨⟨coefficientTriadicUnit, coefficientTriadicUnitInverse,
    coefficientTriadicUnit_mul_inverse,
    by rw [mul_comm, coefficientTriadicUnit_mul_inverse]⟩, rfl⟩

private theorem coefficientTriadic_element_factorization :
    coefficientTriadicUniformizer ^ 3 =
      (3 : NumberField.RingOfIntegers Q.K) * coefficientTriadicUnit := by
  apply RingOfIntegers.coe_injective
  change (Q.tau - 1) ^ 3 = 3 * (2 * Q.tau - Q.tau ^ 2)
  linear_combination Q.tau_cubic

theorem coefficient_span_three_eq_uniformizer_cube :
    Ideal.span {(3 : NumberField.RingOfIntegers Q.K)} =
      Ideal.span {coefficientTriadicUniformizer} ^ 3 := by
  rw [Ideal.span_singleton_pow, coefficientTriadic_element_factorization,
    mul_comm (3 : NumberField.RingOfIntegers Q.K) coefficientTriadicUnit]
  exact (Ideal.span_singleton_mul_left_unit coefficientTriadicUnit_isUnit 3).symm

private theorem coefficientField_finrank : Module.finrank ℚ Q.K = 3 := by
  rw [coefficientPowerBasis.finrank, coefficientPowerBasis_dim]

theorem coefficientTriadicPrime_absNorm :
    Ideal.absNorm (Ideal.span {coefficientTriadicUniformizer}) = 3 := by
  have hthree : Ideal.absNorm
      (Ideal.span {(3 : NumberField.RingOfIntegers Q.K)}) = 27 := by
    calc
      Ideal.absNorm
          (Ideal.span {(3 : NumberField.RingOfIntegers Q.K)}) =
        3 ^ Module.finrank ℤ (NumberField.RingOfIntegers Q.K) := by
          simpa using
            (Ideal.absNorm_span_natCast
              (S := NumberField.RingOfIntegers Q.K) 3)
      _ = 27 := by
        rw [RingOfIntegers.rank, coefficientField_finrank]
        norm_num
  have h := congrArg Ideal.absNorm
    coefficient_span_three_eq_uniformizer_cube
  rw [hthree, map_pow] at h
  have hpow :
      Ideal.absNorm (Ideal.span {coefficientTriadicUniformizer}) ^ 3 =
        3 ^ 3 := by
    norm_num at h ⊢
    exact h.symm
  exact Nat.pow_left_injective (by norm_num : 3 ≠ 0) hpow

theorem coefficientTriadicPrime_isPrime :
    (Ideal.span {coefficientTriadicUniformizer} :
      Ideal (NumberField.RingOfIntegers Q.K)).IsPrime := by
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [coefficientTriadicPrime_absNorm]
  exact (Nat.irreducible_iff_nat_prime 3).mpr Nat.prime_three

theorem coefficientTriadicPrime_mem_primesOver :
    Ideal.span {coefficientTriadicUniformizer} ∈
      Ideal.primesOver (Ideal.span {(3 : ℤ)})
        (NumberField.RingOfIntegers Q.K) := by
  refine ⟨coefficientTriadicPrime_isPrime, ?_⟩
  letI : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 3
  apply (Ideal.liesOver_iff_dvd_map
    coefficientTriadicPrime_isPrime.ne_top).mpr
  rw [Ideal.map_span, Set.image_singleton, map_ofNat,
    coefficient_span_three_eq_uniformizer_cube]
  exact dvd_pow_self _ (by norm_num)

private theorem eq_of_dvd_of_absNorm_eq_three
    {P I : Ideal (NumberField.RingOfIntegers Q.K)}
    (hdiv : P ∣ I) (hPne : P ≠ ⊤) (hI : I.absNorm = 3) : P = I := by
  have hle : I ≤ P := Ideal.dvd_iff_le.mp hdiv
  have hnormDvd : P.absNorm ∣ 3 := by
    rw [← hI]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hPnorm : P.absNorm = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hnormDvd with hOne | hThree
    · exact False.elim (hPne (Ideal.absNorm_eq_one_iff.mp hOne))
    · exact hThree
  obtain ⟨J, hJ⟩ := hdiv
  have hnorm := congrArg Ideal.absNorm hJ
  rw [map_mul, hPnorm, hI] at hnorm
  have hJnorm : J.absNorm = 1 := by omega
  have hJtop : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJnorm
  rw [hJtop, mul_top] at hJ
  exact hJ.symm

theorem coefficient_prime_over_three_eq
    (P : Ideal (NumberField.RingOfIntegers Q.K))
    (hP : P ∈ Ideal.primesOver (Ideal.span {(3 : ℤ)})
      (NumberField.RingOfIntegers Q.K)) :
    P = Ideal.span {coefficientTriadicUniformizer} := by
  have hprime : Prime P :=
    Ideal.prime_of_mem_primesOver (by norm_num) hP
  letI : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime 3
  have hPthree : P ∣ Ideal.span
      {(3 : NumberField.RingOfIntegers Q.K)} := by
    have hmap := (Ideal.liesOver_iff_dvd_map hP.1.ne_top).mp hP.2
    simpa only [Ideal.map_span, Set.image_singleton, map_ofNat] using hmap
  rw [coefficient_span_three_eq_uniformizer_cube] at hPthree
  have hPuniformizer : P ∣ Ideal.span {coefficientTriadicUniformizer} :=
    hprime.dvd_of_dvd_pow hPthree
  exact eq_of_dvd_of_absNorm_eq_three hPuniformizer hP.1.ne_top
    coefficientTriadicPrime_absNorm

end

end MazurTorsion.XOneEighteenTwoDivisionTriadicPrime
end

/- === END Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D58 === -/

/- === BEGIN Conjectures.CenterManuscripts.MazurRemainingOrders.FortyNine === -/
section
/- Adapted from https://github.com/Vilin97/MazurTheorem
   at 9327963d4ec14fba49c7b14b004fd00707ffc2e9
   License under Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Changes for version 4.36 include reorganizing the files, reducing
   dependencies and adapting the proofs. The diagonal exclusion uses
   the elementary parity of primitive integral homogeneous coordinates.
-/

/- MazurTorsion/NumberTheory/XZeroFortyNineTransfer.lean -/
/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/

open MazurTorsion
open MazurTorsion.XZeroFortyNine

theorem Conjectures.CenterManuscripts.PlaneCubicCompactQuery.mzRO_FortyNine : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P = 49 → ∃ x y : ℚ, y^2 = x*(x^2+21*x+112) ∧ x ≠ 0) := by
  intro E _ P h49
  have hnot : ∀ n : ℕ, ¬ (49 ∣ n) → (n : ℕ) • P ≠ 0 := by
    intro n hn hzero
    exact hn (h49 ▸ addOrderOf_dvd_of_nsmul_eq_zero hzero)
  let R : E.toAffine.Point := (7 : ℕ) • P
  have hRorder : addOrderOf R = 7 := by
    dsimp only [R]
    rw [addOrderOf_nsmul' P (by norm_num), h49]
    norm_num
  have hR0 : R ≠ 0 := by
    dsimp only [R]
    exact hnot 7 (by norm_num)
  have hR2 : R + R ≠ 0 := by
    intro hzero
    apply hnot 14 (by norm_num)
    simpa only [R, ← two_nsmul, ← mul_nsmul] using hzero
  have hR3 : R + R + R ≠ 0 := by
    intro hzero
    apply hnot 21 (by norm_num)
    calc
      (21 : ℕ) • P = (3 : ℕ) • ((7 : ℕ) • P) := by
        rw [← mul_nsmul]
      _ = R + R + R := by
        dsimp only [R]
        abel
      _ = 0 := hzero
  obtain ⟨b, c, u, hu, hb, h00, e, heR, hdisc, -, -⟩ :=
    Kubert.exists_tateNormalCurve_scaled E R hR2 hR3
  have horigin0 :
      (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (Kubert.tateNormalCurve b c).toAffine.Point) ≠ 0 := by
    rw [← heR]
    exact fun hzero ↦ hR0 (e.injective (by simpa using hzero))
  have hsevenOrigin :
      (7 : ℕ) • (WeierstrassCurve.Affine.Point.some 0 0 h00 :
        (Kubert.tateNormalCurve b c).toAffine.Point) = 0 := by
    rw [← heR, ← map_nsmul]
    exact e.map_eq_zero_iff.mpr
      (hRorder ▸ addOrderOf_nsmul_eq_zero R)
  obtain ⟨hc, hrel⟩ :=
    Kubert.orderSeven_tate_relation b c hb h00 horigin0 hsevenOrigin
  obtain ⟨d, hd0, hd1, hbeq, hceq⟩ :=
    Kubert.orderSeven_parametrization b c hb hc hrel
  subst b
  subst c
  have hfamilyDelta :
      (Kubert.tateNormalCurve (d ^ 3 - d ^ 2) (d ^ 2 - d)).Δ ≠ 0 := by
    rw [← hdisc]
    exact mul_ne_zero (pow_ne_zero 12 hu) E.isUnit_Δ.ne_zero
  letI : (Kubert.orderSevenFamily d).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    simpa only [Kubert.orderSevenFamily, Kubert.orderSevenB,
      Kubert.orderSevenC] using hfamilyDelta
  change E.toAffine.Point ≃+
    (Kubert.orderSevenFamily d).toAffine.Point at e
  have heR' : e R = Kubert.orderSevenOrigin d := by
    exact heR.trans
      (WeierstrassCurve.Affine.Point.some_eq_some _ rfl rfl)
  let Q : (Kubert.orderSevenFamily d).toAffine.Point := e P
  have hQorder : addOrderOf Q = 49 := by
    dsimp only [Q]
    rw [AddEquiv.addOrderOf_eq]
    exact h49
  have hsevenQ : (7 : ℕ) • Q = Kubert.orderSevenOrigin d := by
    dsimp only [Q]
    rw [← map_nsmul]
    simpa only [R] using heR'
  have hkernel :
      Kubert.orderSevenPointMap d ((7 : ℕ) • Q) = 0 := by
    rw [hsevenQ]
    exact Kubert.orderSevenPointMap_origin d
  cases hQeq : Q with
  | zero =>
      rw [hQeq] at hQorder
      have hfalse : (1 : ℕ) = 49 := by
        rw [← hQorder]
        exact (addOrderOf_zero
          (G := (Kubert.orderSevenFamily d).toAffine.Point)).symm
      norm_num at hfalse
  | some x y hP =>
      rw [hQeq] at hQorder hkernel
      have hB :=
        (Kubert.orderSevenResidualHauptmodul_spec_of_order_fortyNine_of_kernel
          hP hQorder hkernel).1
      have hG := Kubert.orderSevenG7F_residual_eq_zero_of_order_fortyNine_of_kernel
        hP hQorder hkernel (Kubert.fricke_ne_residual d x y hd0 hd1)
      exact extract (Kubert.orderSevenFrickeParameter_ne_zero d) hB hG
end

/- === END Conjectures.CenterManuscripts.MazurRemainingOrders.FortyNine === -/
