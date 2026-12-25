import Mathlib

theorem Conjectures.MolsTen.OrthogonalPairTransversal : (∀ n : ℕ, ∀ X Y : Fin n → Fin n → Fin n, (∀ r c₁ c₂, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → ∀ s : Fin n, ∃ f : Fin n → Fin n, (∀ r, X r (f r) = s) ∧ Function.Injective f ∧ Function.Injective (fun r => Y r (f r))) := by
  intro n X Y h s
  obtain ⟨hXr, hXc, -, -, hXY⟩ := h
  have hex : ∀ r, ∃ c, X r c = s := by
    intro r
    have hbij := Finite.injective_iff_bijective.mp
      (fun a b hab => hXr r a b hab)
    exact hbij.2 s
  choose f hf using hex
  refine ⟨f, hf, ?_, ?_⟩
  · intro r₁ r₂ hfr
    have h2 : X r₂ (f r₁) = s := by
      rw [hfr]
      exact hf r₂
    exact hXc r₁ r₂ (f r₁) ((hf r₁).trans h2.symm)
  · intro r₁ r₂ hYr
    exact (hXY r₁ (f r₁) r₂ (f r₂) ((hf r₁).trans (hf r₂).symm) hYr).1
