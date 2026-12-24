import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D30

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenDyadicGeneratorCertificate.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

namespace MazurTorsion.XOneEighteenDyadicGeneratorCertificate

open MazurTorsion.XOneEighteenDyadicCubicCertificate

def one : CubicResidue := ![1, 0, 0]

def cubicPow (x : CubicResidue) : ℕ → CubicResidue
  | 0 => one
  | n + 1 => mul (cubicPow x n) x

def normalizedGenerator : CubicResidue := ![7, 10, 1]

def firstGenerator : CubicResidue :=
  -cubicPow normalizedGenerator 8 + 3 * cubicPow normalizedGenerator 7 -
    8 * cubicPow normalizedGenerator 5 + 6 * cubicPow normalizedGenerator 4 +
    8 * cubicPow normalizedGenerator 3 - 7 * cubicPow normalizedGenerator 2 -
    3 * normalizedGenerator + 3 * one

def secondGenerator : CubicResidue :=
  -cubicPow normalizedGenerator 6 + 3 * cubicPow normalizedGenerator 5 -
    cubicPow normalizedGenerator 4 - 4 * cubicPow normalizedGenerator 3 +
    3 * cubicPow normalizedGenerator 2 + 3 * normalizedGenerator - one

def thirdGenerator : CubicResidue :=
  -mul
    (cubicPow normalizedGenerator 3 - cubicPow normalizedGenerator 2 + one)
    (cubicPow normalizedGenerator 5 - 3 * cubicPow normalizedGenerator 4 +
      cubicPow normalizedGenerator 3 + 4 * cubicPow normalizedGenerator 2 -
      3 * normalizedGenerator - 4 * one)

def fourthGenerator : CubicResidue :=
  -mul
    (cubicPow normalizedGenerator 3 - 2 * cubicPow normalizedGenerator 2 +
      normalizedGenerator + one)
    (cubicPow normalizedGenerator 3 - cubicPow normalizedGenerator 2 -
      2 * normalizedGenerator - one)

def generator : Fin 4 → CubicResidue :=
  ![firstGenerator, secondGenerator, thirdGenerator, fourthGenerator]

theorem generator_eq :
    generator = ![![15, 1, 5], ![12, 11, 11], ![14, 6, 2], ![2, 0, 2]] := by
  decide +kernel

def maskedProduct (mask : Fin 16) : CubicResidue :=
  mul (if mask.val.testBit 0 then generator 0 else one) <|
    mul (if mask.val.testBit 1 then generator 1 else one) <|
      mul (if mask.val.testBit 2 then generator 2 else one)
        (if mask.val.testBit 3 then generator 3 else one)

def nonzeroMask (i : Fin 15) : Fin 16 :=
  ⟨i.val + 1, by omega⟩

theorem maskedProduct_nonzeroMask (i : Fin 15) :
    maskedProduct (nonzeroMask i) = candidate i := by
  decide +kernel +revert

theorem maskedProduct_nonsquare (i : Fin 15) :
    ¬ XOneEighteenDyadicCubicCertificate.IsSquare
      (maskedProduct (nonzeroMask i)) := by
  rw [maskedProduct_nonzeroMask]
  exact candidate_nonsquare i

end MazurTorsion.XOneEighteenDyadicGeneratorCertificate
