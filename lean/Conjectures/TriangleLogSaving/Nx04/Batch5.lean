import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice5a0 : ∀ j ∈ nbr 5, j < 17 → ∀ k ∈ nbr 5 ∩ nbr j, ∀ p ∈ ties 5 j k, det 5 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice5a17 : ∀ j ∈ nbr 5, 17 ≤ j → j < 27 → ∀ k ∈ nbr 5 ∩ nbr j, ∀ p ∈ ties 5 j k, det 5 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice5a27 : ∀ j ∈ nbr 5, 27 ≤ j → ∀ k ∈ nbr 5 ∩ nbr j, ∀ p ∈ ties 5 j k, det 5 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass5 : root 5 := by
  intro j hj
  by_cases lt17 : j < 17
  · exact slice5a0 j hj lt17
  by_cases lt27 : j < 27
  · exact slice5a17 j hj (by omega) lt27
  exact slice5a27 j hj (by omega)

end XFour
