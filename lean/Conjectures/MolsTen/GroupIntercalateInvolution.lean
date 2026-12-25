import Mathlib

theorem Conjectures.MolsTen.GroupIntercalateInvolution : ∀ (G : Type) [Group G] (r₁ r₂ c₁ c₂ : G), r₁ ≠ r₂ → c₁ ≠ c₂ → ((r₁ * c₁ = r₂ * c₂ ∧ r₁ * c₂ = r₂ * c₁) ↔ (r₂⁻¹ * r₁ = c₂ * c₁⁻¹ ∧ (c₂ * c₁⁻¹) * (c₂ * c₁⁻¹) = 1 ∧ c₂ * c₁⁻¹ ≠ 1)) := by
  intro G _ r₁ r₂ c₁ c₂ _ hc
  constructor
  · rintro ⟨h₁, h₂⟩
    have ha : r₂⁻¹ * r₁ = c₂ * c₁⁻¹ := by
      calc r₂⁻¹ * r₁ = r₂⁻¹ * (r₁ * c₁) * c₁⁻¹ := by group
        _ = r₂⁻¹ * (r₂ * c₂) * c₁⁻¹ := by rw [h₁]
        _ = c₂ * c₁⁻¹ := by group
    have hb : r₂⁻¹ * r₁ = c₁ * c₂⁻¹ := by
      calc r₂⁻¹ * r₁ = r₂⁻¹ * (r₁ * c₂) * c₂⁻¹ := by group
        _ = r₂⁻¹ * (r₂ * c₁) * c₂⁻¹ := by rw [h₂]
        _ = c₁ * c₂⁻¹ := by group
    have heq : c₂ * c₁⁻¹ = c₁ * c₂⁻¹ := ha.symm.trans hb
    have hsq : (c₂ * c₁⁻¹) * (c₂ * c₁⁻¹) = 1 := by
      nth_rewrite 1 [heq]
      group
    have hne : c₂ * c₁⁻¹ ≠ 1 := by
      intro h
      apply hc
      calc c₁ = (c₂ * c₁⁻¹) * c₁ := by rw [h]; group
        _ = c₂ := by group
    exact ⟨ha, hsq, hne⟩
  · rintro ⟨ha, hsq, -⟩
    have heq : c₂ * c₁⁻¹ = c₁ * c₂⁻¹ := by
      calc c₂ * c₁⁻¹ = ((c₂ * c₁⁻¹) * (c₂ * c₁⁻¹)) * (c₁ * c₂⁻¹) := by group
        _ = c₁ * c₂⁻¹ := by rw [hsq]; group
    constructor
    · calc r₁ * c₁ = r₂ * (r₂⁻¹ * r₁) * c₁ := by group
        _ = r₂ * (c₂ * c₁⁻¹) * c₁ := by rw [ha]
        _ = r₂ * c₂ := by group
    · calc r₁ * c₂ = r₂ * (r₂⁻¹ * r₁) * c₂ := by group
        _ = r₂ * (c₁ * c₂⁻¹) * c₂ := by rw [ha, heq]
        _ = r₂ * c₁ := by group
