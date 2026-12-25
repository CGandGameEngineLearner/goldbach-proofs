import Mathlib

theorem Conjectures.MolsTen.PrimeCompleteMolsCount : ∀ (p : ℕ) [NeZero p], Nat.Prime p → (∀ a b : ZMod p, a ≠ 0 → b ≠ 0 → a ≠ b → (∀ r c₁ c₂ : ZMod p, a * r + c₁ = a * r + c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ZMod p, a * r₁ + c = a * r₂ + c → r₁ = r₂) ∧ (∀ r c₁ c₂ : ZMod p, b * r + c₁ = b * r + c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : ZMod p, b * r₁ + c = b * r₂ + c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂ : ZMod p, a * r₁ + c₁ = a * r₂ + c₂ → b * r₁ + c₁ = b * r₂ + c₂ → r₁ = r₂ ∧ c₁ = c₂)) ∧ (Finset.univ.filter (fun a : ZMod p => a ≠ 0)).card = p - 1 := by
  intro p _ hp
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · intro a b ha hb hab
    refine ⟨fun r c₁ c₂ h => add_left_cancel h,
      fun r₁ r₂ c h => mul_left_cancel₀ ha (add_right_cancel h),
      fun r c₁ c₂ h => add_left_cancel h,
      fun r₁ r₂ c h => mul_left_cancel₀ hb (add_right_cancel h), ?_⟩
    intro r₁ c₁ r₂ c₂ h₁ h₂
    have hsub : (a - b) * r₁ = (a - b) * r₂ := by
      linear_combination h₁ - h₂
    have hr : r₁ = r₂ := mul_left_cancel₀ (sub_ne_zero.mpr hab) hsub
    refine ⟨hr, ?_⟩
    rw [hr] at h₁
    exact add_left_cancel h₁
  · have hset : Finset.univ.filter (fun a : ZMod p => a ≠ 0) = Finset.univ.erase 0 := by
      ext a
      simp
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
