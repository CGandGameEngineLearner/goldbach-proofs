import Mathlib

theorem Conjectures.MolsTen.TransversalDesignBlockCount : (∀ (k : ℕ) (α : Type) [Fintype α] [DecidableEq α] (blocks : Finset (Fin k → α)) (i j : Fin k), i ≠ j → (∀ x y : α, ∃! b : Fin k → α, b ∈ blocks ∧ b i = x ∧ b j = y) → blocks.card = (Fintype.card α) ^ 2) := by
  intro k α _ _ blocks i j _ h
  let f : ↥blocks → α × α := fun b => (b.val i, b.val j)
  have hf : Function.Bijective f := by
    constructor
    · intro b c e
      have e₁ : b.val i = c.val i := congrArg Prod.fst e
      have e₂ : b.val j = c.val j := congrArg Prod.snd e
      exact Subtype.ext ((h (c.val i) (c.val j)).unique ⟨b.property, e₁, e₂⟩ ⟨c.property, rfl, rfl⟩)
    · rintro ⟨x, y⟩
      obtain ⟨b, ⟨hb, hi, hj⟩, _⟩ := h x y
      exact ⟨⟨b, hb⟩, Prod.ext hi hj⟩
  simpa only [Fintype.card_coe, Fintype.card_prod, pow_two] using
    Fintype.card_congr (Equiv.ofBijective f hf)
