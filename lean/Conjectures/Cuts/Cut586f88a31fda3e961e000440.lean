import Mathlib

-- child 1 zh: 在 x2 < 1000000 的范围内证明同一条结论。
-- child 1 en: Prove the same conclusion on the range x2 below 1000000.
-- child 2 zh: 在 1000000 ≤ x2 的范围内证明同一条结论。
-- child 2 en: Prove the same conclusion on the range 1000000 at most x2.

theorem Conjectures.Cuts.Cut586f88a31fda3e961e000440
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 < 1000000 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → 1000000 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 % (6 : ℕ) = (4 : ℕ) → ∃ (x6 : ℕ) (x7 : ℕ), Nat.Prime x6 ∧ Nat.Prime x7 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * x2 ∧ (2 : ℕ) * x2 ≤ (6 : ℕ) * x6 ∧ |(↑x6 : ℤ) + (↑x7 : ℤ) - (↑x2 : ℤ)| ≤ (2 : ℤ)) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨max a b, ?_⟩
  intro x2 hx2
  by_cases h : x2 < 1000000
  · exact ha x2 (le_trans (le_max_left a b) hx2) h
  · exact hb x2 (le_trans (le_max_right a b) hx2) (le_of_not_gt h)
