import Mathlib



theorem Conjectures.MolsTen.NormalizedCompleteMapping : (∀ (G : Type) [Group G] (φ : G → G), (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) → (∀ r₁ r₂ : G, φ r₁ * r₁⁻¹ = φ r₂ * r₂⁻¹ → r₁ = r₂) → ∃ ψ : G → G, ψ 1 = 1 ∧ (∀ r₁ r₂ : G, ψ r₁ = ψ r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, ψ r₁ * r₁⁻¹ = ψ r₂ * r₂⁻¹ → r₁ = r₂)) := by
  intro G _ φ inj diff
  refine ⟨fun r => (φ 1)⁻¹ * φ r,inv_mul_cancel _,?_,?_⟩
  · exact fun x y h => inj x y (mul_left_cancel h)
  · intro x y h
    rw [mul_assoc,mul_assoc] at h
    exact diff x y (mul_left_cancel h)
