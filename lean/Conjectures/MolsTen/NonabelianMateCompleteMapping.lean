import Mathlib

theorem Conjectures.MolsTen.NonabelianMateCompleteMapping : ∀ (G : Type) [Group G] [Fintype G] (Y : G → G → G), (∀ r c₁ c₂ : G, Y r c₁ = Y r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : G, Y r₁ c = Y r₂ c → r₁ = r₂) → (∀ r₁ c₁ r₂ c₂ : G, r₁ * c₁ = r₂ * c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → ∃ φ : G → G, (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, φ r₁ * r₁⁻¹ = φ r₂ * r₂⁻¹ → r₁ = r₂) := by
  intro G _ _ Y hYr hYc hO
  have hex : ∀ s : G, ∃ r : G, Y r s = 1 := by
    intro s
    exact Finite.injective_iff_surjective.mp (fun r₁ r₂ h => hYc r₁ r₂ s h) 1
  choose r hr using hex
  refine ⟨fun s => r s * s, ?_, ?_⟩
  · intro s₁ s₂ h
    change r s₁ * s₁ = r s₂ * s₂ at h
    exact (hO (r s₁) s₁ (r s₂) s₂ h (by rw [hr s₁, hr s₂])).2
  · intro s₁ s₂ h
    change (r s₁ * s₁) * s₁⁻¹ = (r s₂ * s₂) * s₂⁻¹ at h
    have e₁ : (r s₁ * s₁) * s₁⁻¹ = r s₁ := by group
    have e₂ : (r s₂ * s₂) * s₂⁻¹ = r s₂ := by group
    rw [e₁, e₂] at h
    have hY : Y (r s₁) s₁ = Y (r s₁) s₂ := by rw [hr s₁, h, hr s₂]
    exact hYr (r s₁) s₁ s₂ hY
