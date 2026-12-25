import Mathlib



theorem Conjectures.MolsTen.CompleteMappingProductFactor : (∀ (G H : Type) [Group G] [Group H] (φ : G → G) (ψ : H → H), (∀ p₁ p₂ : G × H, (φ p₁.1, ψ p₁.2) = (φ p₂.1, ψ p₂.2) → p₁ = p₂) → (∀ p₁ p₂ : G × H, (φ p₁.1 * p₁.1⁻¹, ψ p₁.2 * p₁.2⁻¹) = (φ p₂.1 * p₂.1⁻¹, ψ p₂.2 * p₂.2⁻¹) → p₁ = p₂) → (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, φ r₁ * r₁⁻¹ = φ r₂ * r₂⁻¹ → r₁ = r₂) ∧ (∀ s₁ s₂ : H, ψ s₁ = ψ s₂ → s₁ = s₂) ∧ (∀ s₁ s₂ : H, ψ s₁ * s₁⁻¹ = ψ s₂ * s₂⁻¹ → s₁ = s₂)) := by
  intro G H _ _ φ ψ h d
  exact ⟨fun x y e => congrArg Prod.fst (h (x,1) (y,1) (Prod.ext e rfl)),
    fun x y e => congrArg Prod.fst (d (x,1) (y,1) (Prod.ext e rfl)),
    fun x y e => congrArg Prod.snd (h (1,x) (1,y) (Prod.ext rfl e)),
    fun x y e => congrArg Prod.snd (d (1,x) (1,y) (Prod.ext rfl e))⟩
