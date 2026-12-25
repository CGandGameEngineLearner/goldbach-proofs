import Mathlib

theorem Conjectures.MolsTen.CompleteMappingOfOrthogonalMate : ∀ (G : Type) [AddCommGroup G] [Fintype G] (Y : G → G → G), (∀ r c₁ c₂ : G, Y r c₁ = Y r c₂ → c₁ = c₂) → (∀ r₁ r₂ c : G, Y r₁ c = Y r₂ c → r₁ = r₂) → (∀ r₁ c₁ r₂ c₂ : G, r₁ + c₁ = r₂ + c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) → ∃ φ : G → G, (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, φ r₁ - r₁ = φ r₂ - r₂ → r₁ = r₂) := by
  intro G _ _ Y hYr hYc hO
  have hex : ∀ r : G, ∃ c : G, Y r c = 0 := by
    intro r
    have hsurj : Function.Surjective (Y r) :=
      Finite.injective_iff_surjective.mp (fun c₁ c₂ h => hYr r c₁ c₂ h)
    exact hsurj 0
  choose c hc using hex
  refine ⟨fun r => r + c r, ?_, ?_⟩
  · intro r₁ r₂ h
    exact (hO r₁ (c r₁) r₂ (c r₂) h (by rw [hc r₁, hc r₂])).1
  · intro r₁ r₂ h
    have hcc : c r₁ = c r₂ := by simpa using h
    have hY : Y r₁ (c r₂) = Y r₂ (c r₂) := by rw [← hcc, hc r₁, hcc, hc r₂]
    exact hYc r₁ r₂ (c r₂) hY
