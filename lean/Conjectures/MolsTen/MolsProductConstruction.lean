import Mathlib

theorem Conjectures.MolsTen.MolsProductConstruction : ∀ (α β : Type) (L₁ M₁ : α → α → α) (L₂ M₂ : β → β → β), (∀ a, Function.Bijective (L₁ a)) → (∀ b, Function.Bijective (fun a => L₁ a b)) → (∀ a, Function.Bijective (M₁ a)) → (∀ b, Function.Bijective (fun a => M₁ a b)) → (∀ a, Function.Bijective (L₂ a)) → (∀ b, Function.Bijective (fun a => L₂ a b)) → (∀ a, Function.Bijective (M₂ a)) → (∀ b, Function.Bijective (fun a => M₂ a b)) → Function.Bijective (fun p : α × α => (L₁ p.1 p.2, M₁ p.1 p.2)) → Function.Bijective (fun p : β × β => (L₂ p.1 p.2, M₂ p.1 p.2)) → (∀ p : α × β, Function.Bijective (fun q : α × β => (L₁ p.1 q.1, L₂ p.2 q.2))) ∧ (∀ q : α × β, Function.Bijective (fun p : α × β => (L₁ p.1 q.1, L₂ p.2 q.2))) ∧ (∀ p : α × β, Function.Bijective (fun q : α × β => (M₁ p.1 q.1, M₂ p.2 q.2))) ∧ (∀ q : α × β, Function.Bijective (fun p : α × β => (M₁ p.1 q.1, M₂ p.2 q.2))) ∧ Function.Bijective (fun p : (α × β) × (α × β) => ((L₁ p.1.1 p.2.1, L₂ p.1.2 p.2.2), (M₁ p.1.1 p.2.1, M₂ p.1.2 p.2.2))) := by
  intro α β L₁ M₁ L₂ M₂ hL₁r hL₁c hM₁r hM₁c hL₂r hL₂c hM₂r hM₂c horth₁ horth₂
  have hprod : ∀ (f₁ : α → α) (f₂ : β → β),
      Function.Bijective f₁ → Function.Bijective f₂ →
      Function.Bijective (fun q : α × β => (f₁ q.1, f₂ q.2)) := by
    intro f₁ f₂ hf₁ hf₂
    have h : (fun q : α × β => (f₁ q.1, f₂ q.2)) = Prod.map f₁ f₂ := rfl
    rw [h]
    exact hf₁.prodMap hf₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact hprod _ _ (hL₁r p.1) (hL₂r p.2)
  · intro q
    exact hprod _ _ (hL₁c q.1) (hL₂c q.2)
  · intro p
    exact hprod _ _ (hM₁r p.1) (hM₂r p.2)
  · intro q
    exact hprod _ _ (hM₁c q.1) (hM₂c q.2)
  · constructor
    · intro p q h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨hL1, hL2⟩, hM1, hM2⟩ := h
      have e₁ : (p.1.1, p.2.1) = (q.1.1, q.2.1) :=
        horth₁.injective (Prod.ext hL1 hM1)
      have e₂ : (p.1.2, p.2.2) = (q.1.2, q.2.2) :=
        horth₂.injective (Prod.ext hL2 hM2)
      simp only [Prod.mk.injEq] at e₁ e₂
      exact Prod.ext (Prod.ext e₁.1 e₂.1) (Prod.ext e₁.2 e₂.2)
    · intro r
      obtain ⟨⟨a, c⟩, h₁⟩ := horth₁.surjective (r.1.1, r.2.1)
      obtain ⟨⟨b, d⟩, h₂⟩ := horth₂.surjective (r.1.2, r.2.2)
      simp only [Prod.mk.injEq] at h₁ h₂
      refine ⟨((a, b), (c, d)), ?_⟩
      exact Prod.ext (Prod.ext h₁.1 h₂.1) (Prod.ext h₁.2 h₂.2)
