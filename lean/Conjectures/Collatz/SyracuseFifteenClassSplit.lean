import Mathlib

theorem Conjectures.Collatz.SyracuseFifteenClassSplit : ∀ n : ℕ, Odd n → (n % 256 = 15 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ 32 ∣ 3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1 ∧ ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 32) < n) ∧ (n % 256 = 143 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 16) ∧ ((3 * ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2) + 1) / 16) < n) := by
  intro n hn
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 15 := by
      use n / 256
      have h := Nat.div_add_mod n 256
      omega
    rw [hq] at ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (rw [Nat.odd_iff]; omega)
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 143 := by
      use n / 256
      have h := Nat.div_add_mod n 256
      omega
    rw [hq] at ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | (rw [Nat.odd_iff]; omega)
