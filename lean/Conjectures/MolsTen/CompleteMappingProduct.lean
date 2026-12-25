import Mathlib

theorem Conjectures.MolsTen.CompleteMappingProduct : ∀ (G H : Type) [Group G] [Group H] (φ : G → G) (ψ : H → H), (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) → (∀ r₁ r₂ : G, φ r₁ * r₁⁻¹ = φ r₂ * r₂⁻¹ → r₁ = r₂) → (∀ s₁ s₂ : H, ψ s₁ = ψ s₂ → s₁ = s₂) → (∀ s₁ s₂ : H, ψ s₁ * s₁⁻¹ = ψ s₂ * s₂⁻¹ → s₁ = s₂) → (∀ p₁ p₂ : G × H, (φ p₁.1, ψ p₁.2) = (φ p₂.1, ψ p₂.2) → p₁ = p₂) ∧ (∀ p₁ p₂ : G × H, (φ p₁.1 * p₁.1⁻¹, ψ p₁.2 * p₁.2⁻¹) = (φ p₂.1 * p₂.1⁻¹, ψ p₂.2 * p₂.2⁻¹) → p₁ = p₂) := by
  intro G H _ _ φ ψ hφ hφθ hψ hψθ
  constructor
  · intro p₁ p₂ h
    exact Prod.ext_iff.mpr ⟨hφ p₁.1 p₂.1 (congrArg Prod.fst h),
      hψ p₁.2 p₂.2 (congrArg Prod.snd h)⟩
  · intro p₁ p₂ h
    exact Prod.ext_iff.mpr ⟨hφθ p₁.1 p₂.1 (congrArg Prod.fst h),
      hψθ p₁.2 p₂.2 (congrArg Prod.snd h)⟩
