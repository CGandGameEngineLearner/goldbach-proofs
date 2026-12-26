import Mathlib

theorem Conjectures.MolsTen.SunflowerPetalCountingIdentity : ∀ (n m : ℕ) (C : Finset (Fin m)) (P : Fin n → Finset (Fin m)), (∀ i, Disjoint C (P i)) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (C ∪ Finset.biUnion Finset.univ P).card = C.card + ∑ i, (P i).card := by
  intro n m C P hC hP
  have hdisj : Disjoint C (Finset.biUnion Finset.univ P) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact hC i
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion]
  intro i _ j _ hij
  exact hP i j hij
