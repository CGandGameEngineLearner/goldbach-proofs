import Mathlib

-- child 1 zh: 在 0 < x1 ≤ 1 上证明同一条结论。
-- child 1 en: Prove the same conclusion on 0 below x1 at most 1.
-- child 2 zh: 在 1 < x1 上证明同一条结论。
-- child 2 en: Prove the same conclusion on 1 below x1.

theorem Conjectures.Cuts.Cutcec2d8d81f75593ed1335124
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ x6 ≥ x5,               ∀ (x8 : ℕ),                 x6 / (2 : ℕ) ≤ x8 →                   x8 ≤ x6 →                     have x11 : ℕ := Max.max (1 : ℕ) ⌈↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3⌉₊;                     ↑{x12 ∈ Finset.Icc (x8 - x11) x8 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x11 / Real.log ↑x6 ^ x1)
    (h₂ : ∀ (x1 : ℝ), (1 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ x6 ≥ x5,               ∀ (x8 : ℕ),                 x6 / (2 : ℕ) ≤ x8 →                   x8 ≤ x6 →                     have x11 : ℕ := Max.max (1 : ℕ) ⌈↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3⌉₊;                     ↑{x12 ∈ Finset.Icc (x8 - x11) x8 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x11 / Real.log ↑x6 ^ x1) :
    (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∃ (x3 : ℝ) (x4 : ℝ),       (0 : ℝ) < x3 ∧         (0 : ℝ) < x4 ∧           ∃ (x5 : ℕ),             ∀ x6 ≥ x5,               ∀ (x8 : ℕ),                 x6 / (2 : ℕ) ≤ x8 →                   x8 ≤ x6 →                     have x11 : ℕ := Max.max (1 : ℕ) ⌈↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3⌉₊;                     ↑{x12 ∈ Finset.Icc (x8 - x11) x8 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x11 / Real.log ↑x6 ^ x1) := by
  intro x1 h0
  by_cases h : x1 ≤ (1 : ℝ)
  · exact h₁ x1 h0 h
  · exact h₂ x1 (lt_of_not_ge h)
