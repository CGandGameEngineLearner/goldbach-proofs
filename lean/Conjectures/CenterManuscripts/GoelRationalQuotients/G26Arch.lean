import Conjectures.CenterManuscripts.GoelRationalQuotients.G24Threshold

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

open Real PowerSum
variable {x y : ℚ} {n B U : ℕ} {S : Finset (Place ℚ)}

theorem arch_close (hS : SmallPrimes U S) (hy : y ≠ 0)
    (height : absLogHeight₁ x ≤ n * (quotientHeight B : ℝ))
    (he : |y| * (accuracy B : ℚ)^n ≤ |x|) :
    absLogHeight₁ x + (n:ℝ) / 2 ≤ proximityOn S (x/y) := by
  have r : (accuracy B : ℚ)^n ≤ |x/y| := by
    rw [abs_div,le_div_iff₀' (abs_pos.mpr hy)]
    exact he
  have h : (accuracy B : ℝ)^n ≤ |((x/y:ℚ):ℝ)| := by exact_mod_cast r
  have hh : 1 ≤ log 3 :=
    (le_log_iff_exp_le (by norm_num)).mpr (exp_one_lt_d9.le.trans (by norm_num))
  have hpos : (0:ℝ) < accuracy B := by unfold accuracy; positivity
  refine le_trans ?_ ((log_le_log (pow_pos hpos n) h).trans (hS.log_bound (x/y)))
  rw [log_pow,accuracy,Nat.cast_pow,log_pow]
  push_cast
  refine (add_le_add_left height _).trans ?_
  have h1 : (n:ℝ) * ((quotientHeight B:ℝ) + 1) ≤ n * (((quotientHeight B:ℝ) + 1) * log 3) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hh) (by positivity)
  linarith only [h1, Nat.cast_nonneg (α := ℝ) n]
end SparseRat
