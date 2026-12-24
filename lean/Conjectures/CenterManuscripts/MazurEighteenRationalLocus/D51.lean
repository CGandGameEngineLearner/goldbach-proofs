import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D50

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionIntegralModel.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Polynomial Module NumberField

namespace MazurTorsion.XOneEighteenTwoDivisionIntegralModel

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionSmallDiscriminant

def normalizedPolynomialInt : Polynomial ℤ :=
  X ^ 9 - 3 * X ^ 8 + 7 * X ^ 6 - 3 * X ^ 5 - 9 * X ^ 4 +
    3 * X ^ 3 + 6 * X ^ 2 - 1

theorem normalizedPolynomialInt_monic : normalizedPolynomialInt.Monic := by
  simp only [normalizedPolynomialInt]
  monicity <;> norm_num

theorem normalizedPolynomialInt_natDegree :
    normalizedPolynomialInt.natDegree = 9 := by
  simp only [normalizedPolynomialInt]
  compute_degree!

theorem normalizedPolynomialInt_map_rat :
    normalizedPolynomialInt.map (algebraMap ℤ ℚ) =
      normalizedPolynomial := by
  norm_num [normalizedPolynomialInt, normalizedPolynomial]

theorem normalizedPolynomialInt_aeval :
    Polynomial.aeval normalizedElement normalizedPolynomialInt = 0 := by
  simpa only [normalizedPolynomialInt, normalizedPolynomial, map_add, map_sub,
    map_mul, map_pow, map_ofNat, map_one, aeval_X] using
      normalizedElement_root

theorem normalizedElement_isIntegral_int :
    IsIntegral ℤ normalizedElement :=
  ⟨normalizedPolynomialInt, normalizedPolynomialInt_monic,
    normalizedPolynomialInt_aeval⟩

def normalizedInteger : NumberField.RingOfIntegers M :=
  ⟨normalizedElement, normalizedElement_isIntegral_int⟩

@[simp]
theorem normalizedInteger_coe :
    (normalizedInteger : M) = normalizedElement := rfl

theorem normalizedInteger_aeval :
    Polynomial.aeval normalizedInteger normalizedPolynomialInt = 0 := by
  rw [← RingOfIntegers.coe_eq_zero_iff]
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  simpa only [← IsScalarTower.algebraMap_eq ℤ
      (NumberField.RingOfIntegers M) M, normalizedInteger_coe,
    ← Polynomial.aeval_def] using normalizedPolynomialInt_aeval

theorem normalizedPolynomialInt_irreducible :
    Irreducible normalizedPolynomialInt := by
  apply normalizedPolynomialInt_monic.irreducible_of_irreducible_map
    (algebraMap ℤ ℚ)
  simpa only [normalizedPolynomialInt_map_rat] using
    normalizedPolynomial_irreducible

theorem normalizedInteger_minpoly :
    minpoly ℤ normalizedInteger = normalizedPolynomialInt := by
  let ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd
    (RingOfIntegers.isIntegral normalizedInteger) normalizedInteger_aeval
  symm
  exact Polynomial.eq_of_monic_of_associated
    normalizedPolynomialInt_monic
    (minpoly.monic (RingOfIntegers.isIntegral normalizedInteger)) <| by
      convert Associated.mul_left (minpoly ℤ normalizedInteger) <|
        associated_one_iff_isUnit.mpr <|
          (normalizedPolynomialInt_irreducible.isUnit_or_isUnit hq).resolve_left <|
            minpoly.not_isUnit ℤ normalizedInteger using 1
      rw [mul_one]

end

end MazurTorsion.XOneEighteenTwoDivisionIntegralModel
