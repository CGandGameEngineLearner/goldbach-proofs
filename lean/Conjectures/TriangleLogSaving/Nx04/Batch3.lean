import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice3a0 : ∀ j ∈ nbr 3, j < 16 → ∀ k ∈ nbr 3 ∩ nbr j, ∀ p ∈ ties 3 j k, det 3 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice3a16 : ∀ j ∈ nbr 3, 16 ≤ j → j < 25 → ∀ k ∈ nbr 3 ∩ nbr j, ∀ p ∈ ties 3 j k, det 3 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice3a25 : ∀ j ∈ nbr 3, 25 ≤ j → ∀ k ∈ nbr 3 ∩ nbr j, ∀ p ∈ ties 3 j k, det 3 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass3 : root 3 := by
  intro j hj
  by_cases lt16 : j < 16
  · exact slice3a0 j hj lt16
  by_cases lt25 : j < 25
  · exact slice3a16 j hj (by omega) lt25
  exact slice3a25 j hj (by omega)

end XFour
