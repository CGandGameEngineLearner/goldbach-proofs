import Conjectures.CenterManuscripts.GoelRationalPowers.R07Iteration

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

variable {B d n : ℕ} {q t : ℚ} {z : ℝ}

def scale (B d : ℕ) := 4^d * B

theorem scale_le (B d : ℕ) : B ≤ scale B d :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem scaled_error (hb : 0 < B) (hn : errStart (scale B d) ≤ n)
    (hr : |q| * rate B ^ n ≤ ((B * (B*B) : ℕ):ℚ)) (R : ℕ) :
    ((4:ℝ)^d * |(q:ℝ)|)^prec (scale B d) R * (R:ℝ)^n ≤ 1 := by
  have h := scale_le B d
  have h0 := hb.trans_le h
  have h1 : rate (scale B d) ≤ rate B := by
    unfold rate
    gcongr
  have v : |(4:ℚ)^d*q| * rate (scale B d)^n ≤
      ((scale B d * (scale B d * scale B d):ℕ):ℚ) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℚ) < 4^d),mul_assoc]
    calc
      _ ≤ (4:ℚ)^d * (|q| * rate B^n) := by
        have := rate_pos (B := scale B d)
        gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_left hr (by positivity)).trans (by
        push_cast
        rw [← mul_assoc,← Nat.cast_ofNat (n := 4),← Nat.cast_pow,← Nat.cast_mul]
        change (scale B d : ℚ) * _ ≤ _
        gcongr)
  have he := rate_error h0 hn v R
  rw [abs_mul,abs_of_pos (by positivity : (0:ℚ) < 4^d)] at he
  exact_mod_cast he

theorem scaled_close (hb : 0 < B) (hd : 0 < d) (hn : errStart (scale B d) ≤ n)
    (hr : |1-t| * rate B ^ n ≤ ((B * (B*B) : ℕ):ℚ)) (R : ℕ)
    (hz : 0 ≤ z) (he : z^d = |(t:ℝ)|) :
    |z - (iterate d t (prec (scale B d) R):ℝ)| * (R:ℝ)^n ≤ z := by
  let e := |((1-t:ℚ):ℝ)|
  have h0 := hb.trans_le (scale_le B d)
  have hc : (4:ℝ)^d * e ≤ 1 := by
    have h := scaled_error hb hn hr 1
    have hp : prec (scale B d) 1 ≠ 0 := by unfold prec; positivity
    apply le_of_pow_le_pow_left₀ hp zero_le_one
    simpa only [Nat.cast_one,one_pow,mul_one] using h
  have hs : 2 * e ≤ 1 := by
    have h4 : (2:ℝ) ≤ 4^d := (by norm_num : (2:ℝ) ≤ 4).trans
      (le_self_pow₀ (by norm_num) hd.ne')
    exact (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)).trans hc
  have ht : 0 ≤ (t:ℝ) := by
    dsimp [e] at hs
    rw [Rat.cast_sub,Rat.cast_one] at hs
    linarith only [hs,le_abs_self (1-(t:ℝ))]
  rw [abs_of_nonneg ht] at he
  have hu : |z-1| ≤ e := by
    refine (near_one hz hd).trans_eq ?_
    simp only [he,e,Rat.cast_sub,Rat.cast_one,abs_sub_comm]
  exact iteration_close hd he hu hs hc _ (by positivity) (scaled_error hb hn hr R)

end SparseRat.Power
