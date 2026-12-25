import Mathlib

theorem Conjectures.Collatz.SyracuseThreeStepResidues : ∀ n : ℕ, Odd n → (n % 16 = 15 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ Odd ((3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) / 2)) ∧ (n % 16 = 7 → Odd ((3 * n + 1) / 2) ∧ Odd ((3 * ((3 * n + 1) / 2) + 1) / 2) ∧ 4 ∣ 3 * ((3 * ((3 * n + 1) / 2) + 1) / 2) + 1) ∧ (n % 16 = 3 → Odd ((3 * n + 1) / 2) ∧ 8 ∣ 3 * ((3 * n + 1) / 2) + 1 ∧ (3 * ((3 * n + 1) / 2) + 1) / 8 < n) := by
  intro n hn
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hn
  constructor
  · intro h
    constructor
    · rw [Nat.odd_iff]; omega
    constructor
    · rw [Nat.odd_iff]; omega
    · rw [Nat.odd_iff]; omega
  constructor
  · intro h
    constructor
    · rw [Nat.odd_iff]; omega
    constructor
    · rw [Nat.odd_iff]; omega
    · omega
  · intro h
    constructor
    · rw [Nat.odd_iff]; omega
    constructor
    · omega
    · omega
