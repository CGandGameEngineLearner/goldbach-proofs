import Conjectures.TriangleLogSaving.Nx06.BothGroups
namespace XCut
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch8a0 : ∀ j ∈ nbr 8, j < 14 → testC 6 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch8a14 : ∀ j ∈ nbr 8, 14 ≤ j → j < 18 → testC 6 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch8a18 : ∀ j ∈ nbr 8, 18 ≤ j → j < 95 → testC 6 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch8a95 : ∀ j ∈ nbr 8, 95 ≤ j → testC 6 [j,8] (nbr 8 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root8 : goodRoot 8 = true := by
  rw [goodRoot, testC, Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  by_cases lt14 : j < 14
  · exact branch8a0 j hj lt14
  by_cases lt18 : j < 18
  · exact branch8a14 j hj (by omega) lt18
  by_cases lt95 : j < 95
  · exact branch8a18 j hj (by omega) lt95
  exact branch8a95 j hj (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch9a0 : ∀ j ∈ nbr 9, j < 15 → testC 6 [j,9] (nbr 9 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch9a15 : ∀ j ∈ nbr 9, 15 ≤ j → j < 20 → testC 6 [j,9] (nbr 9 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch9a20 : ∀ j ∈ nbr 9, 20 ≤ j → testC 6 [j,9] (nbr 9 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root9 : goodRoot 9 = true := by
  rw [goodRoot, testC, Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  by_cases lt15 : j < 15
  · exact branch9a0 j hj lt15
  by_cases lt20 : j < 20
  · exact branch9a15 j hj (by omega) lt20
  exact branch9a20 j hj (by omega)

end XCut
