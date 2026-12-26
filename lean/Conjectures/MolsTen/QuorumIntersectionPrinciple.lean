import Mathlib

theorem Conjectures.MolsTen.QuorumIntersectionPrinciple : ∀ (n : ℕ) (A B : Finset (Fin n)), n < A.card + B.card → ∃ x, x ∈ A ∧ x ∈ B := by
  intro n A B h
  by_contra hcon
  push_neg at hcon
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact hcon x hxA hxB
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hle : (A ∪ B).card ≤ n := by
    calc (A ∪ B).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  omega
