import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice4a0 : ∀ j ∈ nbr 4, j < 16 → ∀ k ∈ nbr 4 ∩ nbr j, ∀ p ∈ ties 4 j k, det 4 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice4a16 : ∀ j ∈ nbr 4, 16 ≤ j → j < 79 → ∀ k ∈ nbr 4 ∩ nbr j, ∀ p ∈ ties 4 j k, det 4 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice4a79 : ∀ j ∈ nbr 4, 79 ≤ j → ∀ k ∈ nbr 4 ∩ nbr j, ∀ p ∈ ties 4 j k, det 4 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass4 : root 4 := by
  intro j hj
  by_cases lt16 : j < 16
  · exact slice4a0 j hj lt16
  by_cases lt79 : j < 79
  · exact slice4a16 j hj (by omega) lt79
  exact slice4a79 j hj (by omega)

end XFour
