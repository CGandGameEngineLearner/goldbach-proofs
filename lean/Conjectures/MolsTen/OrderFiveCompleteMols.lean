import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.MolsTen.OrderFiveCompleteMols : (∃ S : Fin 4 → Fin 5 → Fin 5 → Fin 5, (∀ a r c₁ c₂, S a r c₁ = S a r c₂ → c₁ = c₂) ∧ (∀ a r₁ r₂ c, S a r₁ c = S a r₂ c → r₁ = r₂) ∧ (∀ a b, a ≠ b → ∀ r₁ c₁ r₂ c₂, S a r₁ c₁ = S a r₂ c₂ → S b r₁ c₁ = S b r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) := by
  refine ⟨fun a r c => ⟨(r.val + (a.val + 1) * c.val) % 5, Nat.mod_lt _ (by decide)⟩, ?_, ?_, ?_⟩ <;> decide
