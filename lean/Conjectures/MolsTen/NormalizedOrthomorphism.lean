import Mathlib

theorem Conjectures.MolsTen.NormalizedOrthomorphism : ∀ (G : Type) [Group G] (θ : G → G), (∀ r₁ r₂ : G, θ r₁ = θ r₂ → r₁ = r₂) → (∀ r₁ r₂ : G, r₁⁻¹ * θ r₁ = r₂⁻¹ * θ r₂ → r₁ = r₂) → ∃ ψ : G → G, ψ 1 = 1 ∧ (∀ r₁ r₂ : G, ψ r₁ = ψ r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, r₁⁻¹ * ψ r₁ = r₂⁻¹ * ψ r₂ → r₁ = r₂) := by
  intro G _ θ hθ hη
  refine ⟨fun r => θ r * (θ 1)⁻¹, ?_, ?_, ?_⟩
  · change θ 1 * (θ 1)⁻¹ = 1
    exact mul_inv_cancel _
  · intro a b h
    change θ a * (θ 1)⁻¹ = θ b * (θ 1)⁻¹ at h
    exact hθ a b (mul_right_cancel h)
  · intro a b h
    change a⁻¹ * (θ a * (θ 1)⁻¹) = b⁻¹ * (θ b * (θ 1)⁻¹) at h
    rw [← mul_assoc, ← mul_assoc] at h
    exact hη a b (mul_right_cancel h)
