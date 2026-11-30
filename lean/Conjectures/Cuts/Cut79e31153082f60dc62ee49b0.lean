import Mathlib

-- child 1 zh: 在 10^10 ≤ x1 ≤ 10^12 上证明同一条 Chebyshev psi 显式界。
-- child 1 en: Prove the same explicit Chebyshev psi bound on 10^10 at most x1 at most 10^12.
-- child 2 zh: 在 10^12 < x1 ≤ 10^14 上证明同一条 Chebyshev psi 显式界。
-- child 2 en: Prove the same explicit Chebyshev psi bound on 10^12 below x1 at most 10^14.

theorem Conjectures.Cuts.Cut79e31153082f60dc62ee49b0
    (h₁ : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h₂ : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 h10 h14
  by_cases h : x1 ≤ (10 : ℝ) ^ (12 : ℕ)
  · exact h₁ x1 h10 h
  · exact h₂ x1 (lt_of_not_ge h) h14
