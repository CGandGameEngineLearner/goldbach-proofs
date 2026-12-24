import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma pass15 : root 15 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice16a0 : ∀ j ∈ nbr 16, j < 56 → ∀ k ∈ nbr 16 ∩ nbr j, ∀ p ∈ ties 16 j k, det 16 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice16a56 : ∀ j ∈ nbr 16, 56 ≤ j → ∀ k ∈ nbr 16 ∩ nbr j, ∀ p ∈ ties 16 j k, det 16 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass16 : root 16 := by
  intro j hj
  by_cases lt56 : j < 56
  · exact slice16a0 j hj lt56
  exact slice16a56 j hj (by omega)

end XFour
