import Conjectures.TriangleLogSaving.Nx06.BothGroups
namespace XCut
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root0 : goodRoot 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root1 : goodRoot 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch2a0 : ∀ j ∈ nbr 2, j < 16 → testC 6 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch2a16 : ∀ j ∈ nbr 2, 16 ≤ j → j < 111 → testC 6 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch2a111 : ∀ j ∈ nbr 2, 111 ≤ j → testC 6 [j,2] (nbr 2 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root2 : goodRoot 2 = true := by
  rw [goodRoot, testC, Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  by_cases lt16 : j < 16
  · exact branch2a0 j hj lt16
  by_cases lt111 : j < 111
  · exact branch2a16 j hj (by omega) lt111
  exact branch2a111 j hj (by omega)

end XCut
