import Mathlib

theorem Conjectures.MolsTen.SmithRulePairwiseOptimality : (∀ p₁ p₂ w₁ w₂ : ℝ, 0 < w₁ → 0 < w₂ → 0 ≤ p₁ → 0 ≤ p₂ → p₁ / w₁ ≤ p₂ / w₂ → w₁ * p₁ + w₂ * (p₁ + p₂) ≤ w₂ * p₂ + w₁ * (p₂ + p₁)) := by
  intro p₁ p₂ w₁ w₂ h₁ h₂ _ _ h
  have e := (div_le_div_iff₀ h₁ h₂).mp h
  nlinarith
