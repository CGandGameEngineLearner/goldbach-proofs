import Mathlib

-- child 1 zh: 对任意正实数 x1，平凡整数非负性事实与「存在更大尺度使带符号加权孪生素数和的绝对值不超过 x1·x4·log x4」同时成立。
-- child 1 en: For every positive real x1, a trivial integer nonnegativity fact holds together with the existence of arbitrarily large scales where the absolute signed twin weight sum is bounded by x1 times x4 log x4.
-- child 2 zh: 每个自然数作为整数都大于 -1。
-- child 2 en: Every natural number is greater than -1 as an integer.

theorem Conjectures.Cuts.Cut339233f4b5ea99e92afa2b57
  (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 →
      (∀ n : ℕ, (0 : ℤ) ≤ (n : ℤ)) ∧
      ∀ (x3 : ℕ), ∃ (x4 : ℕ), x3 < x4 ∧
        |∑ x5 ∈ Finset.range (x4 + (1 : ℕ)),
            ↑(ArithmeticFunction.moebius x5) *
              (ArithmeticFunction.vonMangoldt x5 * Real.log (x5 : ℝ) +
                ∑ x6 ∈ x5.divisors,
                  ArithmeticFunction.vonMangoldt x6 *
                    ArithmeticFunction.vonMangoldt (x5 / x6)) *
              if Nat.Prime (x5 + (2 : ℕ)) then Real.log ((x5 : ℝ) + (2 : ℝ))
              else (0 : ℝ)| ≤ x1 * (x4 : ℝ) * Real.log (x4 : ℝ))
  (h₂ : ∀ n : ℕ, (-1 : ℤ) < (n : ℤ)) :
  (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℕ), x3 < x4 ∧ |∑ x5 ∈ Finset.range (x4 + (1 : ℕ)), ↑(ArithmeticFunction.moebius x5) * (ArithmeticFunction.vonMangoldt x5 * Real.log ↑x5 + ∑ x6 ∈ x5.divisors, ArithmeticFunction.vonMangoldt x6 * ArithmeticFunction.vonMangoldt (x5 / x6)) * if Nat.Prime (x5 + (2 : ℕ)) then Real.log (↑x5 + (2 : ℝ)) else (0 : ℝ)| ≤ x1 * ↑x4 * Real.log ↑x4) := by
  intro x1 hx1
  exact (h₁ x1 hx1).2
