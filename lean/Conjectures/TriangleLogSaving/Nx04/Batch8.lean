import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice8a0 : ∀ j ∈ nbr 8, j < 16 → ∀ k ∈ nbr 8 ∩ nbr j, ∀ p ∈ ties 8 j k, det 8 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice8a16 : ∀ j ∈ nbr 8, 16 ≤ j → j < 24 → ∀ k ∈ nbr 8 ∩ nbr j, ∀ p ∈ ties 8 j k, det 8 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice8a24 : ∀ j ∈ nbr 8, 24 ≤ j → ∀ k ∈ nbr 8 ∩ nbr j, ∀ p ∈ ties 8 j k, det 8 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass8 : root 8 := by
  intro j hj
  by_cases lt16 : j < 16
  · exact slice8a0 j hj lt16
  by_cases lt24 : j < 24
  · exact slice8a16 j hj (by omega) lt24
  exact slice8a24 j hj (by omega)

end XFour
