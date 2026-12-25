import Mathlib

theorem Conjectures.MolsTen.LatinIsotopyOrthogonal : ∀ (ι : Type) (X Y : ι → ι → ι) (α β γ δ : Equiv.Perm ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂) → (∀ r₁ c₁ r₂ c₂ : ι, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → ∃ X' Y' : ι → ι → ι, (∀ r c : ι, X' r c = γ (X (α r) (β c))) ∧ (∀ r c : ι, Y' r c = δ (Y (α r) (β c))) ∧ (∀ r c₁ c₂ : ι, X' r c₁ = X' r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, X' r₁ c = X' r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂ : ι, Y' r c₁ = Y' r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, Y' r₁ c = Y' r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : ι, X' r₁ c₁ = X' r₂ c₂ → Y' r₁ c₁ = Y' r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) := by
  intro ι X Y α β γ δ hXr hXc hYr hYc hpair
  refine ⟨fun r c => γ (X (α r) (β c)), fun r c => δ (Y (α r) (β c)),
    fun r c => rfl, fun r c => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    change γ (X (α r) (β c₁)) = γ (X (α r) (β c₂)) at h
    exact β.injective (hXr (α r) (β c₁) (β c₂) (γ.injective h))
  · intro r₁ r₂ c h
    change γ (X (α r₁) (β c)) = γ (X (α r₂) (β c)) at h
    exact α.injective (hXc (α r₁) (α r₂) (β c) (γ.injective h))
  · intro r c₁ c₂ h
    change δ (Y (α r) (β c₁)) = δ (Y (α r) (β c₂)) at h
    exact β.injective (hYr (α r) (β c₁) (β c₂) (δ.injective h))
  · intro r₁ r₂ c h
    change δ (Y (α r₁) (β c)) = δ (Y (α r₂) (β c)) at h
    exact α.injective (hYc (α r₁) (α r₂) (β c) (δ.injective h))
  · intro r₁ c₁ r₂ c₂ hX hY
    change γ (X (α r₁) (β c₁)) = γ (X (α r₂) (β c₂)) at hX
    change δ (Y (α r₁) (β c₁)) = δ (Y (α r₂) (β c₂)) at hY
    obtain ⟨hr, hc⟩ := hpair (α r₁) (β c₁) (α r₂) (β c₂)
      (γ.injective hX) (δ.injective hY)
    exact ⟨α.injective hr, β.injective hc⟩
