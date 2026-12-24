import Conjectures.TriangleLogSaving.Nx06.BothGroups
namespace XCut
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch3a0 : ∀ j ∈ nbr 3, j < 17 → testC 6 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch3a17 : ∀ j ∈ nbr 3, 17 ≤ j → j < 45 → testC 6 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch3a45 : ∀ j ∈ nbr 3, 45 ≤ j → testC 6 [j,3] (nbr 3 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root3 : goodRoot 3 = true := by
  rw [goodRoot, testC, Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  by_cases lt17 : j < 17
  · exact branch3a0 j hj lt17
  by_cases lt45 : j < 45
  · exact branch3a17 j hj (by omega) lt45
  exact branch3a45 j hj (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch4a0 : ∀ j ∈ nbr 4, j < 16 → testC 6 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch4a16 : ∀ j ∈ nbr 4, 16 ≤ j → testC 6 [j,4] (nbr 4 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root4 : goodRoot 4 = true := by
  rw [goodRoot, testC, Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  by_cases lt16 : j < 16
  · exact branch4a0 j hj lt16
  exact branch4a16 j hj (by omega)

end XCut
