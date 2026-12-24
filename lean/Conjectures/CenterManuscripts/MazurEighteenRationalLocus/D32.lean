import Mathlib

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenDyadicProjection.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

namespace MazurTorsion.XOneEighteenDyadicProjection

def rootMod128 : ZMod 128 := 74

def coeffAAt (S : ZMod 128) : ZMod 128 := 9 * (S ^ 2 - 2 * S - 2)

def coeffBAt (S : ZMod 128) : ZMod 128 := 81 * (S ^ 2 + 2 * S - 7)

def coeffA : ZMod 128 := coeffAAt rootMod128

def coeffB : ZMod 128 := coeffBAt rootMod128

theorem rootMod128_cubic :
    rootMod128 ^ 3 - 3 * rootMod128 - 10 = 0 := by
  decide

theorem coeffA_eq : coeffA = 62 := by
  decide

theorem coeffB_eq : coeffB = 65 := by
  decide

theorem integral_projection_mod128 :
    ∀ X Y : ZMod 128,
      Y ^ 2 = X * (X ^ 2 + coeffA * X + coeffB) →
        ∃ Z : ZMod 128, Z ^ 2 = X := by
  decide +kernel

end MazurTorsion.XOneEighteenDyadicProjection
