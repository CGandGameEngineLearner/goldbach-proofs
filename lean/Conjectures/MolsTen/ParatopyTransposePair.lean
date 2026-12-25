import Mathlib

theorem Conjectures.MolsTen.ParatopyTransposePair : ∀ (ι : Type) (X Y : ι → ι → ι), (∀ r c₁ c₂ : ι, X r c₁ = X r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, X r₁ c = X r₂ c → r₁ = r₂) → (∀ r c₁ c₂ : ι, Y r c₁ = Y r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : ι, Y r₁ c = Y r₂ c → r₁ = r₂) → (∀ r₁ c₁ r₂ c₂ : ι, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → (∀ r c₁ c₂ : ι, X c₁ r = X c₂ r → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, X c r₁ = X c r₂ → r₁ = r₂) ∧ (∀ r c₁ c₂ : ι, Y c₁ r = Y c₂ r → c₁ = c₂) ∧ (∀ r₁ r₂ c : ι, Y c r₁ = Y c r₂ → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : ι, X c₁ r₁ = X c₂ r₂ → Y c₁ r₁ = Y c₂ r₂ → r₁ = r₂ ∧ c₁ = c₂) := by
  intro ι X Y hXr hXc hYr hYc hO
  refine ⟨fun r c₁ c₂ h => hXc c₁ c₂ r h, fun r₁ r₂ c h => hXr c r₁ r₂ h,
    fun r c₁ c₂ h => hYc c₁ c₂ r h, fun r₁ r₂ c h => hYr c r₁ r₂ h, ?_⟩
  intro r₁ c₁ r₂ c₂ h₁ h₂
  obtain ⟨hc, hr⟩ := hO c₁ r₁ c₂ r₂ h₁ h₂
  exact ⟨hr, hc⟩
