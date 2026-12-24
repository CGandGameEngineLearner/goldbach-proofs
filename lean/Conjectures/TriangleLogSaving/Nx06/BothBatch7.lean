import Conjectures.TriangleLogSaving.Nx06.BothGroups
namespace XCut
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch7a0 : ∀ j ∈ nbr 7, j < 18 → testC 6 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma branch7a18 : ∀ j ∈ nbr 7, 18 ≤ j → testC 6 [j,7] (nbr 7 ∩ nbr j) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 190000000 in
lemma root7 : goodRoot 7 = true := by
  rw [goodRoot, testC, Bool.and_eq_true]
  refine ⟨by decide +kernel,decide_eq_true ?_⟩
  intro j hj
  by_cases lt18 : j < 18
  · exact branch7a0 j hj lt18
  exact branch7a18 j hj (by omega)

end XCut
