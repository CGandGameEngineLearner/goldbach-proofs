import Mathlib

theorem Conjectures.Collatz.SyracuseOneHundredNineClassDescent : (∀ n : ℕ, Odd n → n % 256 = 109 → Odd ((3 * (n) + 1) / 8) ∧ Odd ((3 * ((3 * (n) + 1) / 8) + 1) / 4) ∧ Odd ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 4) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 4) + 1) / 2) + 1) / 2) ∧ (3 * ((3 * ((3 * ((3 * (n) + 1) / 8) + 1) / 4) + 1) / 2) + 1) / 2 < n) := by
  intro n hn h
  simp only [Nat.odd_iff] at *
  omega
