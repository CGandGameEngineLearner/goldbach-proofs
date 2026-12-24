import Conjectures.CenterManuscripts.FieldUnitEquation.U01Generator

/-
SPDX-License-Identifier: Apache-2.0
Effective unit solutions via lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Luke Sernau after Alpöge et al.
with Claude, Copyright 2026 Anthropic, PBC. The shared height and radical
results are used through the verified Merel and Serre modules.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
The entry file contains the full Apache 2.0 license and notices.
-/

namespace EffectiveUnits

open NumberField Real Module Polynomial

-- Leaving the base dependent on the input lets the bound stay symbolic.
def heightCost (n m : ℕ) : ℕ :=
  3 * (m + discrCost n) + (n + 2) ^ (4096 ^ 9) * (1 + n) ^ (2 ^ 22)

def coeffCost (n m : ℕ) : ℕ := 3 ^ (n * (heightCost n m + 1))

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1200000 in
theorem unit_height {l : List ℚ} {a x : K} {n m : ℕ}
    (ha : Generator a l) (hl : Small n l) (hm : 0 < m)
    (hx : Localized (m : K) x) (hy : Localized (m : K) (1 - x)) :
    absLogHeight₁ x ≤ heightCost n m := by
  have ne : x ≠ 1 := fun eq ↦ hy.1 (sub_eq_zero.mpr eq.symm)
  have h := Abc.abc_inequality_slope_two 0 hx.1 ne
  rw [Nat.cast_zero, zero_add, div_one, Nat.zero_add, Nat.mul_one,
      show (2 : ℝ) + 1 = 3 by norm_num] at h
  have hm' := (radical_le hm hx hy).trans (Real.log_le_self (Nat.cast_nonneg _))
  have hd := ha.discriminant hl
  have hdim : 1 ≤ (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  have hlog := Real.log_nonneg hdim
  have hl' : Real.log (finrank ℚ K) ≤ (n : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast ha.rank hl)
  apply h.trans
  unfold heightCost
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hm' hd) (by norm_num))
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by simp) _)
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hl' _) _) (by positivity) (by positivity))

theorem ratio_box {x : ℚ} {t : ℕ} (h : absLogHeight₁ x ≤ t) :
    x.num.natAbs ≤ 3 ^ t ∧ x.den ≤ 3 ^ t := by
  have eq := absLogHeight₁_ratCast (K := ℚ) x
  rw [Rat.cast_id] at eq
  have pos : 0 < max (x.num.natAbs : ℝ) x.den :=
    lt_of_lt_of_le (by exact_mod_cast x.den_pos) (le_max_right _ _)
  have ht : max (x.num.natAbs : ℝ) x.den ≤ (3 : ℝ) ^ t := by
    calc
      _ = rexp (absLogHeight₁ x) := by rw [eq, exp_log pos]
      _ ≤ rexp t := exp_le_exp.mpr h
      _ = rexp 1 ^ t := by simp
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) _
  exact_mod_cast max_le_iff.mp ht

theorem minpoly_box {x : K} {n m : ℕ} (hd : finrank ℚ K ≤ n)
    (height : absLogHeight₁ x ≤ heightCost n m) (j : ℕ) :
    ((minpoly ℚ x).coeff j).num.natAbs ≤ coeffCost n m ∧
    ((minpoly ℚ x).coeff j).den ≤ coeffCost n m := by
  apply ratio_box
  have low := absLogHeight₁_le_affineAbsLogHeight
    (fun i : Fin (j + 1) ↦ (minpoly ℚ x).coeff i) (Fin.last j)
  have up := affineAbsLogHeight_coeff_minpoly_le (K := ℚ) (N := j + 1) x
  apply (low.trans up).trans
  push_cast
  have := absLogHeight₁_nonneg x
  gcongr

end EffectiveUnits
