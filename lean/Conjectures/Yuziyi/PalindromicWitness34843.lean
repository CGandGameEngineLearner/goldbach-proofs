import Mathlib

theorem Conjectures.Yuziyi.PalindromicWitness34843 : (by
      exact ∃ p : ℕ, p % 10 = 3 ∧
        (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
        Nat.Prime (p - 2) ∧ Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6)) := by
  refine ⟨34843, by decide, by decide, ?_, ?_, ?_, ?_⟩
  all_goals norm_num
