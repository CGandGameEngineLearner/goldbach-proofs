import Mathlib

theorem Conjectures.Goldbach.AlpogeDoubledSelectorWeightEndpoint : (∀ θ : ℝ,
  -2 ≤ θ → θ ≤ 2 →
  0 ≤ (1 - |θ| / 2) / 2 ∧ (1 - |θ| / 2) / 2 ≤ 1 / 2 ∧ (θ = 2 ∨ θ = -2 ∨ 0 < (1 - |θ| / 2) / 2)) := by
  intro θ h1 h2
  have habs : |θ| ≤ 2 := abs_le.mpr ⟨by linarith, h2⟩
  have hnn := abs_nonneg θ
  refine ⟨by linarith, by linarith, ?_⟩
  rcases lt_or_eq_of_le habs with h | h
  · exact Or.inr (Or.inr (by linarith))
  · rcases (abs_eq (by norm_num)).mp h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
