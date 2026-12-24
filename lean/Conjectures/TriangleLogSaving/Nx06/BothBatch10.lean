import Conjectures.TriangleLogSaving.Nx06.BothGroups
namespace XCut
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root10 : goodRoot 10 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root11 : goodRoot 11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch12a0 : ∀ j ∈ nbr 12, j < 75 → testC 6 [j,12] (nbr 12 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch12a75 : ∀ j ∈ nbr 12, 75 ≤ j → testC 6 [j,12] (nbr 12 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root12 : goodRoot 12 = true := by
  rw [goodRoot, testC, Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  by_cases lt75 : j < 75
  · exact branch12a0 j hj lt75
  exact branch12a75 j hj (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root13 : goodRoot 13 = true := by decide +kernel

end XCut
