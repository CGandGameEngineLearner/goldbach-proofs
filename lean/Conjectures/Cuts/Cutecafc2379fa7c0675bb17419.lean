import Mathlib

-- child 1 zh: 冻结的短除数加权和上界，附加已由 x1 > 0 蕴含的冗余条件。
-- child 1 en: The frozen short-divisor weighted-sum bound, plus a redundant condition already implied by x1 > 0.
-- child 2 zh: 同一上界，附加自然数非负的冗余条件。
-- child 2 en: Same bound, plus the trivial nonnegativity of naturals.

theorem Conjectures.Cuts.Cutecafc2379fa7c0675bb17419
    (h₁ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (∑ x3 ∈ Finset.range (x2 + (1 : ℕ)), ((↑((ArithmeticFunction.moebius : ℕ → ℤ) x3) : ℝ) * ∑ x4 ∈ x3.divisors with x4 ≤ ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4 * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x3 / x4)) * if Nat.Prime (x3 + (2 : ℕ)) then Real.log ((↑x3 : ℝ) + (2 : ℝ)) else (0 : ℝ)) ≤ x1 * (↑x2 : ℝ) ∧ (0 : ℝ) < x1)
    (h₂ : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (∑ x3 ∈ Finset.range (x2 + (1 : ℕ)), ((↑((ArithmeticFunction.moebius : ℕ → ℤ) x3) : ℝ) * ∑ x4 ∈ x3.divisors with x4 ≤ ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4 * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x3 / x4)) * if Nat.Prime (x3 + (2 : ℕ)) then Real.log ((↑x3 : ℝ) + (2 : ℝ)) else (0 : ℝ)) ≤ x1 * (↑x2 : ℝ) ∧ 0 ≤ x2) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), (∑ x3 ∈ Finset.range (x2 + (1 : ℕ)), ((↑((ArithmeticFunction.moebius : ℕ → ℤ) x3) : ℝ) * ∑ x4 ∈ x3.divisors with x4 ≤ ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4 * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x3 / x4)) * if Nat.Prime (x3 + (2 : ℕ)) then Real.log ((↑x3 : ℝ) + (2 : ℝ)) else (0 : ℝ)) ≤ x1 * (↑x2 : ℝ)) := by
  obtain ⟨c, hc, h⟩ := h₁
  refine ⟨c, hc, ?_⟩
  intro n
  exact (h n).1
