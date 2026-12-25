import Mathlib

theorem Conjectures.MolsTen.PrimeOrderOrthogonalPair : ∀ p : ℕ, Nat.Prime p → ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 → a ≠ b → (∀ r c₁ c₂ : ZMod p, a * r + c₁ = a * r + c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ZMod p, a * r₁ + c = a * r₂ + c → r₁ = r₂) ∧ (∀ r c₁ c₂ : ZMod p, b * r + c₁ = b * r + c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ZMod p, b * r₁ + c = b * r₂ + c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : ZMod p, a * r₁ + c₁ = a * r₂ + c₂ → b * r₁ + c₁ = b * r₂ + c₂ → r₁ = r₂ ∧ c₁ = c₂) := by
  intro p hp a b ha hb hab
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨fun r c₁ c₂ h => add_left_cancel h,
    fun r₁ r₂ c h => mul_left_cancel₀ ha (add_right_cancel h),
    fun r c₁ c₂ h => add_left_cancel h,
    fun r₁ r₂ c h => mul_left_cancel₀ hb (add_right_cancel h), ?_⟩
  intro r₁ c₁ r₂ c₂ h1 h2
  have hsub : (a - b) * r₁ = (a - b) * r₂ := by
    linear_combination h1 - h2
  have hr : r₁ = r₂ := mul_left_cancel₀ (sub_ne_zero.mpr hab) hsub
  refine ⟨hr, ?_⟩
  rw [hr] at h1
  exact add_left_cancel h1
