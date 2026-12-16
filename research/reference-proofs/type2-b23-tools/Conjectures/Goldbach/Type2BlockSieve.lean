import Mathlib

open scoped BigOperators

namespace Conjectures.Goldbach.Type2BlockSieve_aux

/-- The finite local upper sieve with an even truncation. -/
def evenCut (hits k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j * hits.choose j

theorem blockBudgetExact (len : ℕ) :
    (∑ i ∈ Finset.range len, (2 : ℚ) * (i + 1) / 2 ^ i) =
      8 - (4 * (len : ℚ) + 8) / 2 ^ len := by
  induction len with
  | zero => norm_num
  | succ len ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
    have hpow : (2 : ℚ) ^ len ≠ 0 := by positivity
    field_simp [hpow]
    ring

theorem blockBudget (len : ℕ) :
    (∑ i ∈ Finset.range len, (2 : ℚ) * (i + 1) / 2 ^ i) ≤ 8 := by
  rw [blockBudgetExact]
  exact sub_le_self _ (by positivity)

/-- Density after tilting the occupied local class by the inverse vacant density. -/
theorem tiltedDensity {p : ℚ} (hp : 1 < p) :
    ((1 / p) * (p / (p - 1))) / (1 + 1 / (p * (p - 1))) =
      p / (p ^ 2 - p + 1) := by
  have hp' : 0 < p := by linarith
  have hm : 0 < p - 1 := sub_pos.mpr hp
  have hb : 0 < p ^ 2 - p + 1 := by
    nlinarith [mul_pos hp' hm]
  have hc : 0 < 1 + 1 / (p * (p - 1)) := by positivity
  field_simp [hp'.ne', hm.ne', hb.ne', hc.ne']

theorem tiltedVariance_le {p : ℚ} (hp : 1 < p) :
    (p / (p ^ 2 - p + 1)) * (1 - p / (p ^ 2 - p + 1)) ≤ 1 / p := by
  have hp' : 0 < p := by linarith
  have hm : 0 < p - 1 := sub_pos.mpr hp
  let b := p ^ 2 - p + 1
  have hb : 0 < b := by
    dsimp [b]
    nlinarith [mul_pos hp' hm]
  have heq : (p / b) * (1 - p / b) = p * (p - 1) ^ 2 / b ^ 2 := by
    field_simp [hb.ne']
    dsimp [b]
    ring
  change (p / b) * (1 - p / b) ≤ 1 / p
  rw [heq]
  apply (div_le_div_iff₀ (sq_pos_of_pos hb) hp').mpr
  have hprod : 0 < p * (p - 1) := mul_pos hp' hm
  dsimp [b]
  nlinarith

end Conjectures.Goldbach.Type2BlockSieve_aux

namespace Conjectures.Goldbach

open Type2BlockSieve_aux

/-- The even Bonferroni majorant and its error, as functions of the number of hits. -/
theorem Type2BlockSieve (hits k : ℕ) :
    (if hits = 0 then 1 else 0 : ℤ) ≤ evenCut hits k ∧
    evenCut hits k ≤ (if hits = 0 then 1 else 0 : ℤ) + hits.choose (2 * k + 1) := by
  cases hits with
  | zero => simp [evenCut, Finset.sum_range_succ']
  | succ hits =>
    have hsign : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [evenCut, Int.alternating_sum_range_choose_eq_choose, hsign, one_mul]
    simp only [Nat.succ_ne_zero, ite_false, zero_add]
    constructor
    · exact Int.natCast_nonneg _
    · exact_mod_cast (show hits.choose (2 * k) ≤ (hits + 1).choose (2 * k + 1) from by
        rw [Nat.choose_succ_succ']
        exact Nat.le_add_right _ _)

end Conjectures.Goldbach
