import Mathlib

theorem Conjectures.MolsTen.CompleteMappingOrthomorphismEquivalence : ∀ (G : Type) [Group G], (∃ φ : G → G, (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, φ r₁ * r₁⁻¹ = φ r₂ * r₂⁻¹ → r₁ = r₂)) ↔ (∃ θ : G → G, (∀ r₁ r₂ : G, θ r₁ = θ r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, r₁⁻¹ * θ r₁ = r₂⁻¹ * θ r₂ → r₁ = r₂)) := by
  intro G _
  constructor
  · rintro ⟨φ, hφ, hθ⟩
    refine ⟨fun r => r * (φ r)⁻¹, ?_, ?_⟩
    · intro a b h
      change a * (φ a)⁻¹ = b * (φ b)⁻¹ at h
      have h2 : φ a * a⁻¹ = φ b * b⁻¹ := by
        have hinv := congrArg Inv.inv h
        simpa [mul_inv_rev] using hinv
      exact hθ a b h2
    · intro a b h
      change a⁻¹ * (a * (φ a)⁻¹) = b⁻¹ * (b * (φ b)⁻¹) at h
      have ha : a⁻¹ * (a * (φ a)⁻¹) = (φ a)⁻¹ := by group
      have hb : b⁻¹ * (b * (φ b)⁻¹) = (φ b)⁻¹ := by group
      rw [ha, hb] at h
      have hinv := congrArg Inv.inv h
      simp only [inv_inv] at hinv
      exact hφ a b hinv
  · rintro ⟨θ, hθ, hη⟩
    refine ⟨fun r => (θ r)⁻¹ * r, ?_, ?_⟩
    · intro a b h
      change (θ a)⁻¹ * a = (θ b)⁻¹ * b at h
      have h2 : a⁻¹ * θ a = b⁻¹ * θ b := by
        have hinv := congrArg Inv.inv h
        simpa [mul_inv_rev] using hinv
      exact hη a b h2
    · intro a b h
      change (θ a)⁻¹ * a * a⁻¹ = (θ b)⁻¹ * b * b⁻¹ at h
      have ha : (θ a)⁻¹ * a * a⁻¹ = (θ a)⁻¹ := by group
      have hb : (θ b)⁻¹ * b * b⁻¹ = (θ b)⁻¹ := by group
      rw [ha, hb] at h
      have hinv := congrArg Inv.inv h
      simp only [inv_inv] at hinv
      exact hθ a b hinv
