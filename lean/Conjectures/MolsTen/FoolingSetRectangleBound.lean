import Mathlib

theorem Conjectures.MolsTen.FoolingSetRectangleBound : ∀ (a b n k : ℕ) (p : Fin n → Fin a × Fin b) (R : Fin k → Finset (Fin a) × Finset (Fin b)), (∀ i, ∃ r, (p i).1 ∈ (R r).1 ∧ (p i).2 ∈ (R r).2) → (∀ r i j, (p i).1 ∈ (R r).1 → (p i).2 ∈ (R r).2 → (p j).1 ∈ (R r).1 → (p j).2 ∈ (R r).2 → i = j) → n ≤ k := by
  intro a b n k p R hcover hatmost
  choose f hf using hcover
  have hinj : Function.Injective f := by
    intro i j hij
    exact hatmost (f i) i j (hf i).1 (hf i).2
      (hij ▸ (hf j).1) (hij ▸ (hf j).2)
  have h := Fintype.card_le_of_injective f hinj
  simpa using h
