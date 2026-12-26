import Mathlib

theorem Conjectures.Collatz.SyracuseTwentyNineClassSplit : (∀ n : ℕ, Odd n → (n % 256 = 29 → Odd ((3 * (n) + 1) / 8) ∧ Odd ((3 * ((3 * (n) + 1) / 8) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 4) ∧ 4 ∣ 3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 4) + 1 ∧ (3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 4) + 1) / 4 < n) ∧ (n % 256 = 157 → Odd ((3 * (n) + 1) / 8) ∧ Odd ((3 * ((3 * (n) + 1) / 8) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 4) + 1) / 2) ∧ ((3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 2) + 1) / 4) + 1) / 2) < n)) := by
  intro n _
  simp only [Nat.odd_iff]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
