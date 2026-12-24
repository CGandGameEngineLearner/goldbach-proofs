import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma pass10 : root 10 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma pass11 : root 11 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice12a0 : ∀ j ∈ nbr 12, j < 41 → ∀ k ∈ nbr 12 ∩ nbr j, ∀ p ∈ ties 12 j k, det 12 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice12a41 : ∀ j ∈ nbr 12, 41 ≤ j → ∀ k ∈ nbr 12 ∩ nbr j, ∀ p ∈ ties 12 j k, det 12 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass12 : root 12 := by
  intro j hj
  by_cases lt41 : j < 41
  · exact slice12a0 j hj lt41
  exact slice12a41 j hj (by omega)

end XFour
