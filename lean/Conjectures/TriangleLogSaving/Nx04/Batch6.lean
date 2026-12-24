import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice6a0 : ∀ j ∈ nbr 6, j < 17 → ∀ k ∈ nbr 6 ∩ nbr j, ∀ p ∈ ties 6 j k, det 6 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice6a17 : ∀ j ∈ nbr 6, 17 ≤ j → j < 94 → ∀ k ∈ nbr 6 ∩ nbr j, ∀ p ∈ ties 6 j k, det 6 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice6a94 : ∀ j ∈ nbr 6, 94 ≤ j → ∀ k ∈ nbr 6 ∩ nbr j, ∀ p ∈ ties 6 j k, det 6 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass6 : root 6 := by
  intro j hj
  by_cases lt17 : j < 17
  · exact slice6a0 j hj lt17
  by_cases lt94 : j < 94
  · exact slice6a17 j hj (by omega) lt94
  exact slice6a94 j hj (by omega)

end XFour
