import Mathlib

/-!
# Local density, large prime divisors and parity

Original formalization of the supplied Prime Predecessors statements
(openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2).
The parity conclusion uses additivity of the number of prime factors
with multiplicity. The squarefree hypothesis then identifies the
distinct factor count and the sign of the Möbius function.
-/

namespace LOne

theorem prod :
    (∀ i1 i2 b1 b2 : ℝ,
      i1 * i2 - b1 * b2 = (i1 - b1) * i2 + b1 * (i2 - b2) ∧
      (|i1| ≤ 1 → |i2| ≤ 1 → |b1| ≤ 1 → |b2| ≤ 1 → |i1 * i2 - b1 * b2| ≤ |i1 - b1| + |i2 - b2|)) ∧
    ((∀ l : ℝ, 3 ≤ l →
        1 - 3 / l + 2 / l ^ 2 = (1 - 1 / l) * (1 - 2 / l) ∧
        (1 - 1 / l) * (1 - 2 / l) ≤ (1 - 1 / l) ^ 2 ∧
        (1 - 1 / l + 1 / l ^ 2) / (1 - 1 / l) = 1 + 1 / (l * (l - 1))) ∧
      (∀ N : ℕ, ∏ l ∈ Finset.Icc 3 N, (1 + 1 / ((l : ℝ) * ((l : ℝ) - 1))) < 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i1 i2 b1 b2
    have he : i1 * i2 - b1 * b2 = (i1 - b1) * i2 + b1 * (i2 - b2) := by ring
    refine ⟨he, ?_⟩
    intro _ hi hb _
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hi)
      (mul_le_of_le_one_left (abs_nonneg _) hb)
  · intro l hl
    have hp : 0 < l := by linarith
    have hl' : 0 < l - 1 := by linarith
    have h1 : 0 < 1 - 1 / l := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
    refine ⟨?_, ?_, ?_⟩
    · field_simp
      ring
    · rw [sq]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) hp.le) _) h1.le
    · field_simp
  · intro N
    by_cases hN : 2 ≤ N
    · have h : (∏ l ∈ Finset.Icc 3 N, (1 + 1 / ((l : ℝ) * ((l : ℝ) - 1)))) ≤
          2 * ((N : ℝ) - 1) / (N : ℝ) := by
        induction N, hN using Nat.le_induction with
        | base => norm_num [Finset.Icc_eq_empty_of_lt]
        | succ n hn ih =>
          have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          rw [← Finset.insert_Icc_right_eq_Icc_add_one (show 3 ≤ n + 1 by omega),
            Finset.prod_insert (by simp), Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
          field_simp
          linarith
      exact h.trans_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < N)).mpr (by linarith))
    · rw [Finset.Icc_eq_empty_of_lt (by omega : N < 3), Finset.prod_empty]
      norm_num

end LOne

namespace LOne

open Finset

theorem logs : ((∀ κ x : ℝ, 0 < κ → κ < 1 / 6 → (5 : ℝ) ^ (1 / ((1 : ℝ) / 2 - 3 * κ)) ≤ x →
        4 * x + 1 < x ^ ((3 : ℝ) / 2 - 3 * κ)) ∧
      (∀ T D1 : ℕ, 2 ≤ T → 1 ≤ D1 → (∀ p ∈ D1.primeFactors, T ≤ p) →
        (∑ p ∈ D1.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (D1 : ℝ) / ((T : ℝ) * Real.log (T : ℝ)))) := by
  constructor
  · intro κ x _ hk hx
    let a := (1 : ℝ) / 2 - 3 * κ
    have ha : 0 < a := by unfold a; linarith
    change (5 : ℝ) ^ (1 / a) ≤ x at hx
    rw [one_div] at hx
    have h1 : 1 < x := (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 5)
      (inv_pos.mpr ha)).trans_le hx
    have h2 : (5 : ℝ) ≤ x ^ a := by
      have h := Real.rpow_le_rpow (by positivity) hx ha.le
      rw [Real.rpow_inv_rpow (by norm_num) ha.ne'] at h
      exact h
    have hp := zero_lt_one.trans h1
    rw [show (3 : ℝ) / 2 - 3 * κ = 1 + a by unfold a; ring,
      Real.rpow_add hp, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]
  · intro T D hT hD h
    have hT1 : (1 : ℝ) < T := by exact_mod_cast hT
    have ht := Real.log_pos hT1
    have htp := zero_lt_one.trans hT1
    have hp (p : ℕ) (h' : p ∈ D.primeFactors) : (T : ℝ) ≤ p := by exact_mod_cast h p h'
    have he : (∏ p ∈ D.primeFactors, (p : ℝ)) ≤ D := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
    have hl := Real.log_le_log (prod_pos fun p h' => htp.trans_le (hp p h')) he
    rw [Real.log_prod (fun p h' => (htp.trans_le (hp p h')).ne')] at hl
    apply (le_div_iff₀ (mul_pos htp ht)).mpr
    rw [sum_mul]
    refine (sum_le_sum fun p h' => ?_).trans hl
    have hq := hp p h'
    apply le_trans _ (Real.log_le_log htp hq)
    rw [one_div, inv_mul_le_iff₀ (htp.trans_le hq)]
    exact mul_le_mul_of_nonneg_right hq ht.le

end LOne

namespace LOne
open ArithmeticFunction
theorem parity :
    (∀ u : ℕ, 1 ≤ u → Odd u → Odd (ArithmeticFunction.cardFactors u) →
      Even (ArithmeticFunction.cardFactors (2 * u)) ∧
      (Squarefree (2 * u) →
        ArithmeticFunction.moebius (2 * u) = 1 ∧
        Even (ArithmeticFunction.cardDistinctFactors (2 * u)))) := by
  intro u h _ ho
  have he : Even (cardFactors (2 * u)) := by
    rw [cardFactors_mul (by decide) (by omega),cardFactors_apply_prime Nat.prime_two]
    exact odd_one.add_odd ho
  refine ⟨he, fun hs => ⟨?_,?_⟩⟩
  · rw [moebius_apply_of_squarefree hs, he.neg_one_pow]
  · rwa [(cardDistinctFactors_eq_cardFactors_iff_squarefree (by omega : 2 * u ≠ 0)).mpr hs]
end LOne

theorem Conjectures.Goldbach.RoughEvenPredLocalDensityAndParityExtract : (by
  classical
  exact
    (∀ i1 i2 b1 b2 : ℝ,
      i1 * i2 - b1 * b2 = (i1 - b1) * i2 + b1 * (i2 - b2) ∧
      (|i1| ≤ 1 → |i2| ≤ 1 → |b1| ≤ 1 → |b2| ≤ 1 → |i1 * i2 - b1 * b2| ≤ |i1 - b1| + |i2 - b2|)) ∧
    ((∀ l : ℝ, 3 ≤ l →
        1 - 3 / l + 2 / l ^ 2 = (1 - 1 / l) * (1 - 2 / l) ∧
        (1 - 1 / l) * (1 - 2 / l) ≤ (1 - 1 / l) ^ 2 ∧
        (1 - 1 / l + 1 / l ^ 2) / (1 - 1 / l) = 1 + 1 / (l * (l - 1))) ∧
      (∀ N : ℕ, ∏ l ∈ Finset.Icc 3 N, (1 + 1 / ((l : ℝ) * ((l : ℝ) - 1))) < 2)) ∧
    ((∀ κ x : ℝ, 0 < κ → κ < 1 / 6 → (5 : ℝ) ^ (1 / ((1 : ℝ) / 2 - 3 * κ)) ≤ x →
        4 * x + 1 < x ^ ((3 : ℝ) / 2 - 3 * κ)) ∧
      (∀ T D1 : ℕ, 2 ≤ T → 1 ≤ D1 → (∀ p ∈ D1.primeFactors, T ≤ p) →
        (∑ p ∈ D1.primeFactors, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (D1 : ℝ) / ((T : ℝ) * Real.log (T : ℝ)))) ∧
    (∀ u : ℕ, 1 ≤ u → Odd u → Odd (ArithmeticFunction.cardFactors u) →
      Even (ArithmeticFunction.cardFactors (2 * u)) ∧
      (Squarefree (2 * u) →
        ArithmeticFunction.moebius (2 * u) = 1 ∧
        Even (ArithmeticFunction.cardDistinctFactors (2 * u))))) := by
  exact ⟨LOne.prod.1,LOne.prod.2,LOne.logs,LOne.parity⟩
