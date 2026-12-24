import Mathlib

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenDyadicCubicCertificate.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

namespace MazurTorsion.XOneEighteenDyadicCubicCertificate

abbrev CubicResidue := Fin 3 → ZMod 16

def mul (x y : CubicResidue) : CubicResidue :=
  ![x 0 * y 0 + x 1 * y 2 + x 2 * y 1,
    x 0 * y 1 + x 1 * y 0 + 3 * (x 1 * y 2 + x 2 * y 1) + x 2 * y 2,
    x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + 3 * x 2 * y 2]

def IsSquare (x : CubicResidue) : Prop :=
  ∃ a b c : ZMod 16, mul ![a, b, c] ![a, b, c] = x

instance (x : CubicResidue) : Decidable (IsSquare x) :=
  by
    unfold IsSquare
    letI d₃ (a b : ZMod 16) : Decidable
        (∃ c : ZMod 16, mul ![a, b, c] ![a, b, c] = x) :=
      Fintype.decidableExistsFintype
    letI d₂ (a : ZMod 16) : Decidable
        (∃ b c : ZMod 16, mul ![a, b, c] ![a, b, c] = x) :=
      Fintype.decidableExistsFintype
    exact Fintype.decidableExistsFintype

def candidate : Fin 15 → CubicResidue :=
  ![![15, 1, 5],
    ![28, 11, 11],
    ![102, 62, 97],
    ![30, 22, 2],
    ![50, 66, 104],
    ![80, 96, 54],
    ![70, 64, 68],
    ![18, 0, 18],
    ![32, 34, 118],
    ![62, 94, 16],
    ![8, 66, 116],
    ![40, 84, 44],
    ![40, 96, 68],
    ![96, 76, 80],
    ![108, 72, 12]]

theorem candidate_nonsquare :
    ∀ i : Fin 15, ¬ IsSquare (candidate i) := by
  decide +kernel

end MazurTorsion.XOneEighteenDyadicCubicCertificate
