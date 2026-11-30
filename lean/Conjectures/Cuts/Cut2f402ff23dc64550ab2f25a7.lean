import Mathlib

-- child 1 zh: 在 0 < x1 ≤ 1/2 上证明同一条结论。
-- child 1 en: Prove the same conclusion on 0 below x1 at most one half.
-- child 2 zh: 在 1/2 < x1 ≤ 1 上证明同一条结论。
-- child 2 en: Prove the same conclusion on one half below x1 at most 1.

theorem Conjectures.Cuts.Cut2f402ff23dc64550ab2f25a7
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1/2 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x9 ≤ x8)
    (h₂ : ∀ (x1 : ℝ), (1/2 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x9 ≤ x8) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ Nat.Prime x9 ∧ ∃ (x10 : Fin (6 : ℕ) → ℕ), x5 = x8 + x9 + ∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ)) ∧ (↑(∑ x11 : Fin (6 : ℕ), (2 : ℕ) ^ (x10 x11 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1 ∧ x9 ≤ x8) := by
  intro x1 h0 h1
  by_cases h : x1 ≤ (1/2 : ℝ)
  · exact h₁ x1 h0 h
  · exact h₂ x1 (lt_of_not_ge h) h1
