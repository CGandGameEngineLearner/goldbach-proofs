import Mathlib

-- child 1 zh: 无序版本：存在阈值，使每个不小于阈值的偶数都可表为两个素数与六个二的正整数次幂之和。
-- child 1 en: Unordered version: some threshold works so every even at or above it is a sum of two primes and six positive powers of two.
theorem Conjectures.Cuts.Cut633450287ab189de4bccc98c
    (unordered :
      ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ))) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → ∃ (x5 : ℕ) (x6 : ℕ), Nat.Prime x5 ∧ Nat.Prime x6 ∧ ∃ (x7 : Fin (6 : ℕ) → ℕ), x2 = x5 + x6 + ∑ x8 : Fin (6 : ℕ), (2 : ℕ) ^ (x7 x8 + (1 : ℕ)) ∧ x6 ≤ x5) := by
  obtain ⟨N, hN⟩ := unordered
  refine ⟨N, fun n hn he => ?_⟩
  obtain ⟨a, b, ha, hb, pw, hsum⟩ := hN n hn he
  by_cases h : a ≤ b
  · exact ⟨b, a, hb, ha, pw, by linear_combination hsum, h⟩
  · exact ⟨a, b, ha, hb, pw, hsum, le_of_not_ge h⟩
