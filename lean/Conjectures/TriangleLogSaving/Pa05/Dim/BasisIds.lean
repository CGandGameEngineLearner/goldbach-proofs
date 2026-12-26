import Conjectures.TriangleLogSaving.Pa05.Dim.Data

/- SPDX-License-Identifier: Apache-2.0
   Exactly the third repair has a redundant pair direction. -/
namespace CollisionSpan
open Finset XFour

def special : Finset ℕ := {2}
def basisIds (k : ℕ) := if k ∈ special then (lit k).erase (optionA k) else lit k

lemma basis_subset (k : ℕ) : basisIds k ⊆ lit k := by
  unfold basisIds
  split
  · exact erase_subset _ _
  · exact Subset.rfl

end CollisionSpan
