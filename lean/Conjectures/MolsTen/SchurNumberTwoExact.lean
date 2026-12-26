import Mathlib

theorem Conjectures.MolsTen.SchurNumberTwoExact : (∀ c : Fin 5 → Bool, ∃ x y : Fin 5, (x.val + 1) + (y.val + 1) ≤ 5 ∧ c x = c y ∧ c x = c ⟨(x.val + y.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩) ∧ (∃ c : Fin 4 → Bool, ∀ x y : Fin 4, (x.val + 1) + (y.val + 1) ≤ 4 → ¬ (c x = c y ∧ c x = c ⟨(x.val + y.val + 1) % 4, Nat.mod_lt _ (by norm_num)⟩)) := by
  decide
