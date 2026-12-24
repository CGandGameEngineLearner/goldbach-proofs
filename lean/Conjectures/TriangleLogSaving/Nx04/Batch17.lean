import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma pass17 : root 17 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice18a0 : ∀ j ∈ nbr 18, j < 75 → ∀ k ∈ nbr 18 ∩ nbr j, ∀ p ∈ ties 18 j k, det 18 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice18a75 : ∀ j ∈ nbr 18, 75 ≤ j → ∀ k ∈ nbr 18 ∩ nbr j, ∀ p ∈ ties 18 j k, det 18 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass18 : root 18 := by
  intro j hj
  by_cases lt75 : j < 75
  · exact slice18a0 j hj lt75
  exact slice18a75 j hj (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma pass19 : root 19 := by decide +kernel

end XFour
