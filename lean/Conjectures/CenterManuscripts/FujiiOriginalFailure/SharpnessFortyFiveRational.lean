import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

open Finset
namespace Fujii.SharpnessFortyFive



def betaTerm (k j : ℕ) : ℚ :=
  4 ^ j / ((k + 1 : ℚ) * ∏ i ∈ range (j+1), (1 + 2 * (k+1 : ℚ) / 45 + i))


def betaCertificate : ℚ :=
  (2/55) * ∑ k ∈ range 72, ∑ j ∈ range 10, betaTerm k j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma betaCertificate_gt : 1293 / 1000 < betaCertificate := by decide +kernel

end Fujii.SharpnessFortyFive
