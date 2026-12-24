import Conjectures.TriangleLogSaving.Nx06.BothGroups
namespace XCut
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch5a0 : ∀ j ∈ nbr 5, j < 17 → testC 6 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch5a17 : ∀ j ∈ nbr 5, 17 ≤ j → j < 56 → testC 6 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch5a56 : ∀ j ∈ nbr 5, 56 ≤ j → testC 6 [j,5] (nbr 5 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root5 : goodRoot 5 = true := by
  rw [goodRoot, testC, Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  by_cases lt17 : j < 17
  · exact branch5a0 j hj lt17
  by_cases lt56 : j < 56
  · exact branch5a17 j hj (by omega) lt56
  exact branch5a56 j hj (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch6a0 : ∀ j ∈ nbr 6, j < 18 → testC 6 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch6a18 : ∀ j ∈ nbr 6, 18 ≤ j → testC 6 [j,6] (nbr 6 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root6 : goodRoot 6 = true := by
  rw [goodRoot, testC, Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  by_cases lt18 : j < 18
  · exact branch6a0 j hj lt18
  exact branch6a18 j hj (by omega)

end XCut
