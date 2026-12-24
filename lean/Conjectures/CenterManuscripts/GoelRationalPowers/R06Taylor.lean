import Conjectures.CenterManuscripts.GoelRationalQuotients.G21Approx

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat.Power

variable {x y e : ℝ}

theorem pow_dist (hx : |x| ≤ 2) (hy : |y| ≤ 2) (k : ℕ) :
    |x^k-y^k| ≤ 3^k * |x-y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1)-y^(k+1) = x * (x^k-y^k) + y^k * (x-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    have yp := pow_le_pow_left₀ (abs_nonneg y) (hy.trans (by norm_num : (2:ℝ) ≤ 3)) k
    calc
      _ ≤ 2 * (3^k * |x-y|) + 3^k * |x-y| :=
        by exact add_le_add (mul_le_mul hx ih (abs_nonneg _) (by norm_num))
             (mul_le_mul_of_nonneg_right yp (abs_nonneg _))
      _ = _ := by ring

theorem pow_linear (hx : |x-1| ≤ e) (hy : |y-1| ≤ 2*e) (he : 2*e ≤ 1) (k : ℕ) :
    |(x^k-y^k) - k * (x-y)| ≤ 4^k * e * |x-y| := by
  have h0 : 0 ≤ e := (abs_nonneg _).trans hx
  have ax : |x| ≤ 2 := by rw [abs_le] at hx ⊢; constructor <;> linarith
  have ay : |y| ≤ 2 := by rw [abs_le] at hy ⊢; constructor <;> linarith
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    rw [Nat.cast_succ,show (x^(k+1)-y^(k+1)) - (k+1:ℝ) * (x-y) =
        ((x^k-y^k) - k * (x-y)) + (x^k-1) * (x-y) + (y-1) * (x^k-y^k) by ring]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul,abs_mul]
    have h3 : (3:ℝ)^k ≤ 4^k := by gcongr; norm_num
    have h1 : |x^k-1| ≤ 4^k * e := by
      have h := pow_dist ax (by norm_num : |(1:ℝ)| ≤ 2) k
      rw [one_pow] at h
      exact h.trans (mul_le_mul h3 hx (by positivity) (by positivity))
    have h2 := (pow_dist ax ay k).trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
    calc
      _ ≤ 4^k * e * |x-y| + 4^k * e * |x-y| + 2*e * (4^k*|x-y|) :=
        by exact add_le_add (add_le_add ih (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)))
             (mul_le_mul hy h2 (abs_nonneg _) (by positivity))
      _ = _ := by ring

theorem near_one {k : ℕ} (hx : 0 ≤ x) (hk : 0 < k) : |x-1| ≤ |x^k-1| := by
  rcases le_total 1 x with h|h
  · have h1 : x ≤ x^k := le_self_pow₀ h hk.ne'
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.trans h1))]
    linarith
  · have h1 : x^k ≤ x := pow_le_of_le_one hx h hk.ne'
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr (h1.trans h))]
    linarith

end SparseRat.Power
