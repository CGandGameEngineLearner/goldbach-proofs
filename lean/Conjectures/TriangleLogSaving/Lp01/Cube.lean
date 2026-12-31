import Conjectures.TriangleLogSaving.Lp01.PBase
namespace LP01
open Finset

def side (S T : Fin 12 → Finset ℕ) (q : Finset (Fin 12)) :=
  Finset.univ.biUnion (fun i => if i ∈ q then S i else T i)
def cube (S T : Fin 12 → Finset ℕ) :=
  Finset.univ.powerset.image (side S T)

variable {S T : Fin 12 → Finset ℕ}
  (hrow : ∀ i, S i ⊆ A ∧ T i ⊆ A ∧ Disjoint (S i) (T i) ∧ same (S i) (T i) ∧
    G (S i) = G (T i)+1)
  (hd : ∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))

include hrow in
lemma side_sub (q : Finset (Fin 12)) : side S T q ⊆ A := by
  intro x hx
  obtain ⟨i,-,hi⟩ := mem_biUnion.mp hx
  split at hi
  · exact (hrow i).1 hi
  · exact (hrow i).2.1 hi

include hd in
lemma side_disj (q : Finset (Fin 12)) :
    (↑(univ : Finset (Fin 12)) : Set (Fin 12)).PairwiseDisjoint (fun i => if i ∈ q then S i else T i) := by
  intro i _ j _ hij
  apply (hd i j hij).mono
  · change (if i ∈ q then S i else T i) ⊆ _
    split
    · exact subset_union_left
    · exact subset_union_right
  · change (if j ∈ q then S j else T j) ⊆ _
    split
    · exact subset_union_left
    · exact subset_union_right

lemma count_rows {W : Finset ℕ} (hw : W ⊆ A) (f : ℕ → Prop) [DecidablePred f] :
    ((rows W).filter f).card = ∑ j ∈ W, ((col j).filter f).card := by
  rw [rows,filter_biUnion]
  apply card_biUnion
  intro i hi j hj hij
  exact (col_pair W hw hi hj hij).mono (filter_subset _ _) (filter_subset _ _)

include hrow hd in
lemma side_count (q : Finset (Fin 12)) (f : ℕ → Prop) [DecidablePred f] :
    ((rows (side S T q)).filter f).card =
    ∑ i, if i ∈ q then ((rows (S i)).filter f).card else ((rows (T i)).filter f).card := by
  rw [count_rows (side_sub hrow q),side,sum_biUnion (side_disj hd q)]
  apply sum_congr rfl
  intro i _
  rw [count_rows (hrow i).1,count_rows (hrow i).2.1]
  split <;> rfl

include hrow hd in
lemma side_same (q : Finset (Fin 12)) : same (side S T q) (side S T ∅) := by
  intro d hd'
  rw [side_count hrow hd,side_count hrow hd]
  apply sum_congr rfl
  intro i _
  simp only [(hrow i).2.2.2.1 d hd',ite_self]

include hrow hd in
lemma side_G (q : Finset (Fin 12)) :
    G (side S T q) = (∑ i, G (T i)) + q.card := by
  rw [G,side_count hrow hd]
  have hq : (∑ i : Fin 12, if i ∈ q then 1 else 0) = q.card := by
    rw [← card_filter]
    simp
  rw [← hq,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (if i ∈ q then G (S i) else G (T i)) = _
  by_cases hi : i ∈ q <;> simp [hi,(hrow i).2.2.2.2]

include hd in
lemma side_mem {a : ℕ} {i : Fin 12} (ha : a ∈ S i ∪ T i) (q : Finset (Fin 12)) :
    a ∈ side S T q ↔ a ∈ (if i ∈ q then S i else T i) := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    by_cases hij : i = j
    · subst i
      exact hj
    · exfalso
      apply disjoint_left.mp (hd i j hij) ha
      split at hj
      · exact mem_union_left _ hj
      · exact mem_union_right _ hj
  · exact fun h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩

include hrow hd in
lemma side_pos {a : ℕ} {i : Fin 12} (ha : a ∈ S i) (q : Finset (Fin 12)) :
    a ∈ side S T q ↔ i ∈ q := by
  rw [side_mem hd (mem_union_left _ ha)]
  have hn : a ∉ T i := disjoint_left.mp (hrow i).2.2.1 ha
  by_cases hi : i ∈ q <;> simp [hi,ha,hn]

end LP01
