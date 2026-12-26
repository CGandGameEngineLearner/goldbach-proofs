import Conjectures.TriangleLogSaving.Ox01.Count
import Conjectures.TriangleLogSaving.Ox01.Base
import Conjectures.TriangleLogSaving.Ox01.Optimal
namespace OX1
open F Finset
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma solve :
    family.card = 105600 ∧ (family.image act).card = 8 ∧
    (family.image fun H => H \ act H).card = 13200 ∧
    (∀ H ∈ family, ∀ K ∈ family, (act H ∪ (K \ act K)) ∈ family) ∧ best.card = 8844 ∧
    (best.filter fun H => act H = leftPair).card = 6336 ∧
    (best.filter fun H => act H = rightPair).card = 2508 := by
  apply counts
  · intro H h
    exact upper h
  · intro k q hk hq
    exact lower hk hq
  · intro k q hk hq
    exact optimal hk hq
end OX1
