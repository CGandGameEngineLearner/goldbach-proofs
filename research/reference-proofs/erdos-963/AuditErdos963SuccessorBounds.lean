import Erdos963SuccessorBounds
import SingleOppositeBound

open Erdos963.Successor

example {W S Y Z : Finset ℤ} {r : ℤ} (h : Classes W S Z r) (hY : Y⊆W)
    (hyr : ∀ y∈Y, 16∣y-9*r) (hS : 5≤S.card) :
    (Y.Nonempty → Z.card≤4) ∧ (2≤Y.card → Z.card≤3) ∧
      (2≤Y.card → 6≤S.card → Z=∅) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨y,hy⟩
    exact single_opposite_card_le_four h hS (hY hy) (hyr _ hy)
  · exact fun h2 => (successor_bounds h hY hyr h2).1 hS
  · exact fun h2 h6 => successor_empty_of_six h hY hyr h2 h6

example {W A Z : Finset ℤ} {r : ℤ} (h : Classes W A Z r) (hA : 2≤A.card) :
    ∃ X Y U V : Finset ℤ, X∪Y=A ∧ Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      Y.card≤X.card ∧ U∪V=Z ∧ Disjoint U V ∧ (∀ z∈U, Erdos963.CommonTriples.IsCommonTo X z) ∧
      (∀ z∈V, Erdos963.CommonTriples.IsCommonTo Y z) ∧
      (5≤Y.card → Z.card ≤ (if X.card=5 then 3 else 0) + (if Y.card=5 then 3 else 0)) :=
  exists_binary_successor_partition h hA

#print axioms Erdos963.IntegerSplit.exists_binary_fibers
#print axioms Erdos963.Successor.successor_value
#print axioms Erdos963.Successor.single_opposite_cover
#print axioms Erdos963.Successor.single_opposite_card_le_four
#print axioms Erdos963.Successor.successors_are_common
#print axioms Erdos963.Successor.successor_empty_of_six
#print axioms Erdos963.Successor.binary_successor_value
#print axioms Erdos963.Successor.binary_successor_count
#print axioms Erdos963.Successor.exists_binary_successor_partition
