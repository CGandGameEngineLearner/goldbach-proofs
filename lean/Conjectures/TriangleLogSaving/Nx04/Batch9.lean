import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice9a0 : ∀ j ∈ nbr 9, j < 16 → ∀ k ∈ nbr 9 ∩ nbr j, ∀ p ∈ ties 9 j k, det 9 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice9a16 : ∀ j ∈ nbr 9, 16 ≤ j → j < 24 → ∀ k ∈ nbr 9 ∩ nbr j, ∀ p ∈ ties 9 j k, det 9 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice9a24 : ∀ j ∈ nbr 9, 24 ≤ j → ∀ k ∈ nbr 9 ∩ nbr j, ∀ p ∈ ties 9 j k, det 9 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass9 : root 9 := by
  intro j hj
  by_cases lt16 : j < 16
  · exact slice9a0 j hj lt16
  by_cases lt24 : j < 24
  · exact slice9a16 j hj (by omega) lt24
  exact slice9a24 j hj (by omega)

end XFour
