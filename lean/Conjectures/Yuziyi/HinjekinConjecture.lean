import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Defs

theorem Conjectures.Yuziyi.HinjekinConjecture : (by
      exact ∃ f : ℕ →. ℕ, Nat.Partrec f ∧
        ((∀ N : ℕ, (f N).Dom) ↔ ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p % 10 = 3 ∧
          (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
          Nat.Prime (p - 2) ∧ Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6))) := by
  by_cases h : ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p % 10 = 3 ∧
      (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
      Nat.Prime (p - 2) ∧ Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6)
  · refine ⟨fun _ => Part.some 0, Nat.Partrec.zero, ?_⟩
    exact ⟨fun _ => h, fun _ _ => trivial⟩
  · refine ⟨fun _ => Part.none, Nat.Partrec.none, ?_⟩
    exact ⟨fun hf => absurd (hf 0) (by simp), fun hp => absurd hp h⟩
