import Mathlib

theorem Conjectures.MolsTen.FiniteFieldSlopeMols : ∀ (K : Type) [Field K] [Fintype K] (a b : K), a ≠ 0 → b ≠ 0 → a ≠ b → (∀ r c₁ c₂ : K, a * r + c₁ = a * r + c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : K, a * r₁ + c = a * r₂ + c → r₁ = r₂) ∧ (∀ r c₁ c₂ : K, b * r + c₁ = b * r + c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : K, b * r₁ + c = b * r₂ + c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : K, a * r₁ + c₁ = a * r₂ + c₂ → b * r₁ + c₁ = b * r₂ + c₂ → r₁ = r₂ ∧ c₁ = c₂) := by
  intro K _ _ a b ha hb hab
  refine ⟨fun r c₁ c₂ h => add_left_cancel h, ?_, fun r c₁ c₂ h => add_left_cancel h, ?_, ?_⟩
  · intro r₁ r₂ c h
    exact mul_left_cancel₀ ha (add_right_cancel h)
  · intro r₁ r₂ c h
    exact mul_left_cancel₀ hb (add_right_cancel h)
  · intro r₁ c₁ r₂ c₂ h₁ h₂
    have hsub : (a - b) * r₁ = (a - b) * r₂ := by
      linear_combination h₁ - h₂
    have hr : r₁ = r₂ :=
      mul_left_cancel₀ (sub_ne_zero.mpr hab) hsub
    refine ⟨hr, ?_⟩
    rw [hr] at h₁
    exact add_left_cancel h₁
