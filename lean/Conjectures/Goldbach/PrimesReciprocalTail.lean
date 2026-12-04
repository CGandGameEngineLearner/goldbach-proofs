import Mathlib

/-!
# An explicit bound for `ω n * log x` against the `x`-budget with `log n`

A technical estimate used when absorbing the imprimitive-character loss `ω(q) log x`
in explicit prime-counting bounds: for `3 ≤ n` and `100 ≤ x`,

`ω n * log x ≤ √x * (log n * log x / (2π) + (3/4) log x + (1/2) log n)`.

It rests on the elementary fact `2 ^ ω n ≤ n` (see `Conjectures.Goldbach.PrimeFactorsCardLog`)
together with `2π ≤ √x * log 2`, which holds for `x ≥ 100`.

## Main results

* `Conjectures.Goldbach.PrimesReciprocalTail_aux.omega_mul_log_le`
* `Conjectures.Goldbach.PrimesReciprocalTail`
-/

namespace Conjectures.Goldbach.PrimesReciprocalTail_aux

open Finset

/-- `2 ^ ω d ≤ d` for `d ≠ 0`. -/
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

/-- `ω d * log 2 ≤ log d` for `d ≠ 0`. -/
lemma card_primeFactors_mul_log_two_le {d : ℕ} (hd : d ≠ 0) :
    (d.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log d := by
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hpow : (2:ℝ) ^ d.primeFactors.card ≤ (d:ℝ) := by
    exact_mod_cast two_pow_card_primeFactors_le hd
  calc (d.primeFactors.card : ℝ) * Real.log 2
      = Real.log ((2:ℝ) ^ d.primeFactors.card) := by rw [Real.log_pow]
    _ ≤ Real.log d := Real.log_le_log (by positivity) hpow

/-- `ω n * log x` is absorbed by the `log n * log x / (2π)` and lower-order terms
of the explicit `x`-budget, for `3 ≤ n` and `100 ≤ x`. -/
lemma omega_mul_log_le {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : 100 ≤ x) :
    (d.primeFactors.card : ℝ) * Real.log x
      ≤ Real.sqrt x * (Real.log (d : ℝ) * Real.log x / (2 * Real.pi)
          + (3 / 4) * Real.log x + (1 / 2) * Real.log (d : ℝ)) := by
  have hd0 : d ≠ 0 := by omega
  have hL2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hs : (10:ℝ) ≤ Real.sqrt x := by
    have h : Real.sqrt 100 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have h100 : Real.sqrt 100 = 10 := by
      rw [show (100:ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hxL : (0:ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
  have hdL : (0:ℝ) ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hω : (d.primeFactors.card : ℝ) * Real.log x
      ≤ (Real.log (d:ℝ) / Real.log 2) * Real.log x := by
    apply mul_le_mul_of_nonneg_right _ hxL
    rw [le_div_iff₀ hL2]
    linarith [card_primeFactors_mul_log_two_le hd0]
  have hc : (1:ℝ) / Real.log 2 ≤ Real.sqrt x / (2 * Real.pi) := by
    rw [div_le_iff₀ hL2, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)]
    have hp3 : Real.pi < 3.1416 := by
      nlinarith [Real.pi_lt_d4]
    nlinarith [hs, hp3, Real.log_two_gt_d9, hL2]
  have hm : (Real.log (d:ℝ) / Real.log 2) * Real.log x
      ≤ Real.sqrt x * (Real.log (d:ℝ) * Real.log x / (2 * Real.pi)) := by
    have h1 : (Real.log (d:ℝ) / Real.log 2) * Real.log x
        = (1 / Real.log 2) * (Real.log (d:ℝ) * Real.log x) := by ring
    have h3 : (Real.sqrt x / (2 * Real.pi)) * (Real.log (d:ℝ) * Real.log x)
        = Real.sqrt x * (Real.log (d:ℝ) * Real.log x / (2 * Real.pi)) := by ring
    rw [h1, ← h3]
    exact mul_le_mul_of_nonneg_right hc (mul_nonneg hdL hxL)
  have hrest : (0:ℝ) ≤ Real.sqrt x * ((3 / 4) * Real.log x + (1 / 2) * Real.log (d : ℝ)) := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    linarith
  have hsplit : Real.sqrt x * (Real.log (d : ℝ) * Real.log x / (2 * Real.pi)
        + (3 / 4) * Real.log x + (1 / 2) * Real.log (d : ℝ))
      = Real.sqrt x * (Real.log (d:ℝ) * Real.log x / (2 * Real.pi))
        + Real.sqrt x * ((3 / 4) * Real.log x + (1 / 2) * Real.log (d : ℝ)) := by ring
  rw [hsplit]
  linarith [hω, hm, hrest]

end Conjectures.Goldbach.PrimesReciprocalTail_aux

open Conjectures.Goldbach.PrimesReciprocalTail_aux in
/-- Bundled form of the imprimitive-loss absorption estimate. -/
theorem Conjectures.Goldbach.PrimesReciprocalTail :
    ∀ d : ℕ, 3 ≤ d → ∀ x : ℝ, 100 ≤ x →
      (d.primeFactors.card : ℝ) * Real.log x
        ≤ Real.sqrt x * (Real.log (d : ℝ) * Real.log x / (2 * Real.pi)
            + (3 / 4) * Real.log x + (1 / 2) * Real.log (d : ℝ)) :=
  fun d hd x hx => omega_mul_log_le hd hx
