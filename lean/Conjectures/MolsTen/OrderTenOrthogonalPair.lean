import Mathlib

set_option maxHeartbeats 3200000 in
theorem Conjectures.MolsTen.OrderTenOrthogonalPair : (∃ X Y : Fin 10 → Fin 10 → Fin 10, (∀ r c₁ c₂, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ r c₁ c₂, Y r c₁ = Y r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c, Y r₁ c = Y r₂ c → r₁ = r₂) ∧ (∀ r₁ c₁ r₂ c₂, X r₁ c₁ = X r₂ c₂ → Y r₁ c₁ = Y r₂ c₂ → r₁ = r₂ ∧ c₁ = c₂)) := by
  refine ⟨fun r c => ⟨(9543210876386902574120759814631286497035041753968281306429577602853194635817420959247063184791368520 / 10 ^ (r.val * 10 + c.val)) % 10, Nat.mod_lt _ (by decide)⟩, fun r c => ⟨(9321087654580241639746781305293956702841209456817312893457060517923468874069123574638590126135274980 / 10 ^ (r.val * 10 + c.val)) % 10, Nat.mod_lt _ (by decide)⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
