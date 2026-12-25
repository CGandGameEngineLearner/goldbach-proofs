import Mathlib

theorem Conjectures.MolsTen.OrthogonalPairIsotopy : ∀ (ι : Type) (X Y : ι → ι → ι) (α β σ τ : ι ≃ ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂) → (∀ r₁ c₁ r₂ c₂ : ι, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → (∀ r c₁ c₂ : ι, σ (X (α r) (β c₁)) = σ (X (α r) (β c₂)) → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, σ (X (α r₁) (β c)) = σ (X (α r₂) (β c)) → r₁ = r₂) ∧ (∀ r c₁ c₂ : ι, τ (Y (α r) (β c₁)) = τ (Y (α r) (β c₂)) → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, τ (Y (α r₁) (β c)) = τ (Y (α r₂) (β c)) → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : ι, σ (X (α r₁) (β c₁)) = σ (X (α r₂) (β c₂)) → τ (Y (α r₁) (β c₁)) = τ (Y (α r₂) (β c₂)) → r₁ = r₂ ∧ c₁ = c₂) := by
  intro ι X Y α β σ τ hXr hXc hYr hYc hO
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    exact β.injective (hXr (α r) (β c₁) (β c₂) (σ.injective h))
  · intro r₁ r₂ c h
    exact α.injective (hXc (α r₁) (α r₂) (β c) (σ.injective h))
  · intro r c₁ c₂ h
    exact β.injective (hYr (α r) (β c₁) (β c₂) (τ.injective h))
  · intro r₁ r₂ c h
    exact α.injective (hYc (α r₁) (α r₂) (β c) (τ.injective h))
  · intro r₁ c₁ r₂ c₂ h₁ h₂
    obtain ⟨hr, hc⟩ := hO (α r₁) (β c₁) (α r₂) (β c₂) (σ.injective h₁) (τ.injective h₂)
    exact ⟨α.injective hr, β.injective hc⟩
