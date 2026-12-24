import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice2a0 : ∀ j ∈ nbr 2, j < 17 → ∀ k ∈ nbr 2 ∩ nbr j, ∀ p ∈ ties 2 j k, det 2 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice2a17 : ∀ j ∈ nbr 2, 17 ≤ j → j < 89 → ∀ k ∈ nbr 2 ∩ nbr j, ∀ p ∈ ties 2 j k, det 2 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice2a89 : ∀ j ∈ nbr 2, 89 ≤ j → ∀ k ∈ nbr 2 ∩ nbr j, ∀ p ∈ ties 2 j k, det 2 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass2 : root 2 := by
  intro j hj
  by_cases lt17 : j < 17
  · exact slice2a0 j hj lt17
  by_cases lt89 : j < 89
  · exact slice2a17 j hj (by omega) lt89
  exact slice2a89 j hj (by omega)

end XFour
