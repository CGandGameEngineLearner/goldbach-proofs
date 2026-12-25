import Mathlib

theorem Conjectures.MolsTen.ProductCodeDistanceAdd : ∀ (m n : ℕ) (α β : Type) [DecidableEq α] [DecidableEq β] (x₁ y₁ : Fin m → α) (x₂ y₂ : Fin n → β), (Finset.univ.filter (fun i : Fin m ⊕ Fin n => Sum.elim (fun i => Sum.inl (x₁ i)) (fun i => Sum.inr (x₂ i)) i ≠ Sum.elim (fun i => Sum.inl (y₁ i)) (fun i => Sum.inr (y₂ i)) i)).card = (Finset.univ.filter (fun i => x₁ i ≠ y₁ i)).card + (Finset.univ.filter (fun i => x₂ i ≠ y₂ i)).card := by
  intro m n α β _ _ x₁ y₁ x₂ y₂
  classical
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp
  · apply Finset.sum_congr rfl
    intro i _
    simp
