import Conjectures.CenterManuscripts.GoelRationalQuotients.G13Bounds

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
namespace SparseRat
def Box (B : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ B ∧ x.den ≤ B

variable {x y : ℚ} {B T n : ℕ}
theorem num_eq_den_abs (x : ℚ) :
    (x.num.natAbs : ℚ) = x.den * |x| := by
  have hx : (x.num : ℚ) = x * x.den :=
    (div_eq_iff (by exact_mod_cast x.den_pos.ne')).mp (Rat.num_div_den x)
  rw [Nat.cast_natAbs, Int.cast_abs, hx, abs_mul, abs_of_pos (show (0:ℚ) < x.den by exact_mod_cast x.den_pos), mul_comm]

theorem Box.pos (hx : Box B x) : 0 < B := x.den_pos.trans_le hx.2
theorem Box.abs_le (hx : Box B x) : |x| ≤ (B : ℚ) := by
  calc |x| ≤ (x.den : ℚ) * |x| := le_mul_of_one_le_left (abs_nonneg _)
        (by exact_mod_cast x.den_pos)
       _ = _ := (num_eq_den_abs x).symm
       _ ≤ _ := by exact_mod_cast hx.1

theorem one_le_abs_mul {x : ℚ} (hx : x ≠ 0) (hB : x.den ≤ B) : 1 ≤ (B : ℚ) * |x| := by
  have h : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)
  calc 1 ≤ (x.num.natAbs : ℚ) := by exact_mod_cast h
       _ = _ := num_eq_den_abs x
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (abs_nonneg _)

theorem pow_separation (hx : Box B x) (hy : Box B y) (hy0 : 0 < y) (hlt : y < x)
    (hn : B ^ 3 * T ≤ n) : (T : ℚ) * y^n < x^n := by
  have b : 0 < (B:ℚ) := by exact_mod_cast hx.pos
  have d : (x-y).den ≤ B*B :=
    (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.sub_den_dvd x y)).trans
      (Nat.mul_le_mul hx.2 hy.2)
  have h := one_le_abs_mul (sub_pos.mpr hlt).ne' d
  rw [abs_of_pos (sub_pos.mpr hlt), Nat.cast_mul] at h
  have rate : (1 + 1/(B:ℚ)^3) * y ≤ x := by
    have u := (le_abs_self y).trans hy.abs_le
    have v := mul_le_mul_of_nonneg_left h b.le
    field_simp
    nlinarith
  have lower : (T:ℚ) < 1 + n * (1/(B:ℚ)^3) := by
    have c : (B:ℚ)^3 * T ≤ n := by exact_mod_cast hn
    rw [mul_one_div]
    exact lt_add_of_pos_of_le zero_lt_one ((le_div_iff₀' (by positivity)).mpr c)
  have u := lower.trans_le (one_add_mul_le_pow ((by norm_num : (-2:ℚ) ≤ 0).trans (by positivity)) n)
  refine (mul_lt_mul_of_pos_right u (pow_pos hy0 n)).trans_le ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) rate _
end SparseRat
