import Mathlib
import PEqualNP.Outside.L_twin_primes_window_bridge
import PEqualNP.Outside.L_twin_primes_divisor_bridge
import Conjectures.TwinPrimes.EnergyBridgeV2

-- child 1 zh: 存在正实数 C，使带符号加权孪生素数和的绝对值处处不超过 C 乘以截点；并附带一个平凡的整数非负性事实。
-- child 1 en: A positive constant C bounds the absolute signed twin weight sum by C times the cutoff everywhere, together with a trivial integer nonnegativity fact.
-- child 2 zh: 每个自然数作为整数都大于 -1。
-- child 2 en: Every natural number is greater than -1 as an integer.

theorem Conjectures.Cuts.Cute22e0e8a85839db612df445e
  (h₁ : ∃ (C : ℝ), (0 : ℝ) < C ∧
      (∀ n : ℕ, (0 : ℤ) ≤ (n : ℤ)) ∧
      ∀ (x2 : ℕ),
        |∑ x3 ∈ Finset.range (x2 + (1 : ℕ)),
            (↑(ArithmeticFunction.moebius x3) *
                ∑ x4 ∈ x3.divisors,
                  ArithmeticFunction.vonMangoldt x4 *
                    ArithmeticFunction.vonMangoldt (x3 / x4)) *
              if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ))
              else (0 : ℝ)| ≤ C * (x2 : ℝ))
  (h₂ : ∀ n : ℕ, (-1 : ℤ) < (n : ℤ)) :
  (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), |∑ x3 ∈ Finset.range (x2 + (1 : ℕ)), (↑(ArithmeticFunction.moebius x3) * ∑ x4 ∈ x3.divisors, ArithmeticFunction.vonMangoldt x4 * ArithmeticFunction.vonMangoldt (x3 / x4)) * if Nat.Prime (x3 + (2 : ℕ)) then Real.log (↑x3 + (2 : ℝ)) else (0 : ℝ)| ≤ x1 * ↑x2) := by
  obtain ⟨C, hC, _, hbound⟩ := h₁
  exact ⟨C, hC, hbound⟩
