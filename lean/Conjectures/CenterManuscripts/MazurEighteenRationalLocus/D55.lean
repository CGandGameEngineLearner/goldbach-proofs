import Mathlib
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D53
import Conjectures.CenterManuscripts.MazurEighteenRationalLocus.D54

/-
Copyright (c) 2026 Vasily Ilin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ilin, OpenAI
-/
/- Adapted from Vilin97/MazurTheorem at
   9327963d4ec14fba49c7b14b004fd00707ffc2e9.
   Source MazurTorsion/NumberTheory/XOneEighteenTwoDivisionExactSignature.lean
   Apache 2.0 https://www.apache.org/licenses/LICENSE-2.0
   This port changes imports, expands local abbreviations and adapts proofs
   and names to version 4.36. Original EllipticCurves material from Michael
   Stoll at 3f8c39c0fc4c0fd0a40e693aa2a9bbda08d9ee1f on GitHub.
-/

open Module NumberField NumberField.InfinitePlace

namespace MazurTorsion.XOneEighteenTwoDivisionExactSignature

noncomputable section

open MazurTorsion.XOneEighteenTwoDivisionArithmetic
open MazurTorsion.XOneEighteenTwoDivisionClassNumber
open MazurTorsion.XOneEighteenTwoDivisionSignature
open MazurTorsion.XOneEighteenTwoDivisionDiscriminant

private theorem exact_signature :
    nrRealPlaces M = 3 ∧ nrComplexPlaces M = 3 := by
  have hsignature := card_add_two_mul_card_eq_rank (K := M)
  rw [finrank_M_over_rat] at hsignature
  have hreal := nrRealPlaces_le_three
  obtain ⟨k, hk⟩ := nrComplexPlaces_odd
  constructor <;> omega

theorem nrRealPlaces_eq_three : nrRealPlaces M = 3 :=
  exact_signature.1

theorem nrComplexPlaces_eq_three : nrComplexPlaces M = 3 :=
  exact_signature.2

end

end MazurTorsion.XOneEighteenTwoDivisionExactSignature
