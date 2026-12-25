import Mathlib

theorem Conjectures.MolsTen.NonabelianCompleteMappingMate : ∀ (G : Type) [Group G] (φ : G → G), (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) → (∀ r₁ r₂ : G, φ r₁ * r₁⁻¹ = φ r₂ * r₂⁻¹ → r₁ = r₂) → ∃ Y : G → G → G, (∀ r c₁ c₂ : G, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : G, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : G, r₁ * c₁ = r₂ * c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂) := by
  intro G _ φ hφ hθ
  refine ⟨fun r c => φ r * c, ?_, ?_, ?_⟩
  · intro r c₁ c₂ h
    change φ r * c₁ = φ r * c₂ at h
    exact mul_left_cancel h
  · intro r₁ r₂ c h
    change φ r₁ * c = φ r₂ * c at h
    exact hφ r₁ r₂ (mul_right_cancel h)
  · intro r₁ c₁ r₂ c₂ hX hY
    change φ r₁ * c₁ = φ r₂ * c₂ at hY
    have hθeq : φ r₁ * r₁⁻¹ = φ r₂ * r₂⁻¹ := by
      calc φ r₁ * r₁⁻¹ = (φ r₁ * c₁) * (r₁ * c₁)⁻¹ := by group
      _ = (φ r₂ * c₂) * (r₂ * c₂)⁻¹ := by rw [hY, hX]
      _ = φ r₂ * r₂⁻¹ := by group
    have hr : r₁ = r₂ := hθ r₁ r₂ hθeq
    refine ⟨hr, ?_⟩
    rw [hr] at hX
    exact mul_left_cancel hX
