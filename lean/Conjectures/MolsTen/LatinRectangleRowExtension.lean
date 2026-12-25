import Mathlib



theorem Conjectures.MolsTen.LatinRectangleRowExtension : (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (X : ι → ι → ι) (R : Finset ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → R.card < Fintype.card ι → ∃ f : ι → ι, (∀ a b : ι, f a = f b → a = b) ∧ ∀ c : ι, ∀ r ∈ R, X r c ≠ f c) := by
  intro ι _ _ X R row col size
  obtain ⟨x,hx⟩ : ∃ x, x ∉ R := by
    by_contra! h
    exact size.not_ge (by rw [← Finset.card_univ]; exact Finset.card_le_card (fun i _ => h i))
  refine ⟨X x,row x,?_⟩
  intro c r hr e
  exact hx ((col r x c e) ▸ hr)
