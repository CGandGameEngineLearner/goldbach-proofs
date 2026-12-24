import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice7a0 : ∀ j ∈ nbr 7, j < 17 → ∀ k ∈ nbr 7 ∩ nbr j, ∀ p ∈ ties 7 j k, det 7 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice7a17 : ∀ j ∈ nbr 7, 17 ≤ j → j < 93 → ∀ k ∈ nbr 7 ∩ nbr j, ∀ p ∈ ties 7 j k, det 7 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice7a93 : ∀ j ∈ nbr 7, 93 ≤ j → ∀ k ∈ nbr 7 ∩ nbr j, ∀ p ∈ ties 7 j k, det 7 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass7 : root 7 := by
  intro j hj
  by_cases lt17 : j < 17
  · exact slice7a0 j hj lt17
  by_cases lt93 : j < 93
  · exact slice7a17 j hj (by omega) lt93
  exact slice7a93 j hj (by omega)

end XFour
