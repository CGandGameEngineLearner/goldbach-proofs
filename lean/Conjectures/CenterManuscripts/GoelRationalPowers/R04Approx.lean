import Conjectures.CenterManuscripts.GoelRationalPowers.R03Hyperplane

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

open Module Real PowerSum
variable {K : IntermediateField ℚ ℝ} [NumberField K] {x : ℚ} {y : K}
  {d B n : ℕ} {S : Finset (Place K)}

def powAcc (d B : ℕ) := 3^(d*(quotientHeight B+1))

theorem arch_estimate (hi : ∀ v, Place.infinite v ∈ S) (hy : y ≠ 0)
    (hdeg : finrank ℚ K ≤ d)
    (height : absLogHeight₁ x ≤ n * (quotientHeight B:ℝ))
    (he : |(y:ℝ)| * (powAcc d B : ℝ)^n ≤ |(x:ℝ)|) :
    absLogHeight₁ x + (n:ℝ)/2 ≤ proximityOn S ((x:K)/y) := by
  have h : (powAcc d B:ℝ)^n ≤ |(((x:K)/y:K):ℝ)| := by
    have hn : K.val y ≠ 0 := (map_ne_zero_iff K.val K.val.injective).mpr hy
    change _ ≤ |K.val ((x:K)/y)|
    rw [map_div₀,map_ratCast,abs_div,le_div_iff₀' (abs_pos.mpr hn)]
    exact he
  have hh : 1 ≤ log 3 :=
    (le_log_iff_exp_le (by norm_num)).mpr (exp_one_lt_d9.le.trans (by norm_num))
  have hpos : (0:ℝ) < powAcc d B := by unfold powAcc; positivity
  have h1 : 0 < (finrank ℚ K:ℝ) := by exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  apply le_of_mul_le_mul_left _ h1
  refine le_trans ?_ ((log_le_log (pow_pos hpos n) h).trans (real_proximity hi _))
  rw [log_pow,powAcc,Nat.cast_pow,log_pow]
  push_cast
  have lo : absLogHeight₁ x + (n:ℝ)/2 ≤ n * ((quotientHeight B:ℝ)+1) :=
    by linarith only [height,Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ d * ((n:ℝ) * ((quotientHeight B:ℝ)+1)) :=
      mul_le_mul (Nat.cast_le.mpr hdeg) lo
        (add_nonneg (absLogHeight₁_nonneg _) (by positivity)) (by positivity)
    _ = n * (d * ((quotientHeight B:ℝ)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hh) (by positivity)

theorem power_height {f : ℕ → ℚ} (hf : Series B f) (hd : 0 < d) (hn : 1 ≤ n)
    (he : f n = x^d) : absLogHeight₁ |x| ≤ n * (quotientHeight B : ℝ) := by
  have hx := hf.height hn
  rw [he,absLogHeight₁_pow] at hx
  have ht := (le_mul_of_one_le_left (absLogHeight₁_nonneg x)
    (show (1:ℝ) ≤ d by exact_mod_cast hd)).trans hx
  have e : absLogHeight₁ |x| = absLogHeight₁ x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,absLogHeight₁_neg]
  rw [e,quotientHeight,Nat.cast_add]
  exact ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

end SparseRat.Power
