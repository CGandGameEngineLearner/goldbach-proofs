import Conjectures.TriangleLogSaving.Nx04.Match

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice13a0 : ∀ j ∈ nbr 13, j < 49 → ∀ k ∈ nbr 13 ∩ nbr j, ∀ p ∈ ties 13 j k, det 13 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice13a49 : ∀ j ∈ nbr 13, 49 ≤ j → ∀ k ∈ nbr 13 ∩ nbr j, ∀ p ∈ ties 13 j k, det 13 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass13 : root 13 := by
  intro j hj
  by_cases lt49 : j < 49
  · exact slice13a0 j hj lt49
  exact slice13a49 j hj (by omega)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice14a0 : ∀ j ∈ nbr 14, j < 62 → ∀ k ∈ nbr 14 ∩ nbr j, ∀ p ∈ ties 14 j k, det 14 j k p.1 p.2 ≠ 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
lemma slice14a62 : ∀ j ∈ nbr 14, 62 ≤ j → ∀ k ∈ nbr 14 ∩ nbr j, ∀ p ∈ ties 14 j k, det 14 j k p.1 p.2 ≠ 0 := by decide +kernel

lemma pass14 : root 14 := by
  intro j hj
  by_cases lt62 : j < 62
  · exact slice14a0 j hj lt62
  exact slice14a62 j hj (by omega)

end XFour
