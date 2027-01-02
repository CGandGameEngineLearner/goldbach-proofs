import Mathlib

theorem Conjectures.Yuziyi.GrandImpliesTwinPrimes : (by
      exact (∀ N : ℕ, ∃ p : ℕ, N < p ∧ p % 10 = 3 ∧
          (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
          Nat.Prime (p - 2) ∧ Nat.Prime p ∧ Nat.Prime (p + 4) ∧ Nat.Prime (p + 6)) →
        ∀ N : ℕ, ∃ q : ℕ, N < q ∧ Nat.Prime q ∧ Nat.Prime (q + 2)) := by
  intro h N
  obtain ⟨p, hp, _, _, hqPrime, hpPrime, _, _⟩ := h (N + 2)
  refine ⟨p - 2, by omega, hqPrime, ?_⟩
  have hAdd : p - 2 + 2 = p := by omega
  rw [hAdd]
  exact hpPrime
