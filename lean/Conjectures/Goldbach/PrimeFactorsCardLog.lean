import Mathlib

/-!
# The number of distinct prime factors is at most `log₂ n`

Mathlib has no bound on `Nat.primeFactors.card` in terms of the size of `n`.
For sieve work one needs the standard estimate
`2 ^ ω n ≤ n` (when `n ≠ 0`), and its logarithmic form
`ω n * log 2 ≤ log n`.

## Main results

* `Conjectures.Goldbach.PrimeFactorsCardLog_aux.two_pow_card_primeFactors_le`
* `Conjectures.Goldbach.PrimeFactorsCardLog_aux.card_primeFactors_mul_log_two_le`
* `Conjectures.Goldbach.PrimeFactorsCardLog_aux.card_primeFactors_le_log`
* `Conjectures.Goldbach.PrimeFactorsCardLog`
-/

namespace Conjectures.Goldbach.PrimeFactorsCardLog_aux

open Finset

/-- The product of the distinct primes dividing `n` is at least `2 ^ ω n`. -/
lemma two_pow_card_primeFactors_le {d : ℕ} (hd : d ≠ 0) :
    2 ^ d.primeFactors.card ≤ d := by
  have h2 : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      have hp' : p.Prime := by
        have h := hp
        simp only [Nat.mem_primeFactors] at h
        exact h.1
      exact hp'.two_le
  exact h2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d))

/-- `ω n * log 2 ≤ log n` for `n ≠ 0`. -/
lemma card_primeFactors_mul_log_two_le {d : ℕ} (hd : d ≠ 0) :
    (d.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log d := by
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hpow : (2:ℝ) ^ d.primeFactors.card ≤ (d:ℝ) := by
    exact_mod_cast two_pow_card_primeFactors_le hd
  calc (d.primeFactors.card : ℝ) * Real.log 2
      = Real.log ((2:ℝ) ^ d.primeFactors.card) := by rw [Real.log_pow]
    _ ≤ Real.log d := Real.log_le_log (by positivity) hpow

/-- `ω n ≤ log n / log 2` for `n ≠ 0`. -/
lemma card_primeFactors_le_log {d : ℕ} (hd : d ≠ 0) :
    (d.primeFactors.card : ℝ) ≤ Real.log d / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  exact card_primeFactors_mul_log_two_le hd

end Conjectures.Goldbach.PrimeFactorsCardLog_aux

open Conjectures.Goldbach.PrimeFactorsCardLog_aux in
/-- Bundled form: the elementary bound on the number of distinct prime factors. -/
theorem Conjectures.Goldbach.PrimeFactorsCardLog :
    (∀ d : ℕ, d ≠ 0 → 2 ^ d.primeFactors.card ≤ d) ∧
      (∀ d : ℕ, d ≠ 0 → (d.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log d) ∧
        (∀ d : ℕ, d ≠ 0 → (d.primeFactors.card : ℝ) ≤ Real.log d / Real.log 2) :=
  ⟨fun d hd => two_pow_card_primeFactors_le hd,
    fun d hd => card_primeFactors_mul_log_two_le hd,
    fun d hd => card_primeFactors_le_log hd⟩
