import Conjectures.CenterManuscripts.GoelRationalPowers.R06Taylor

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

def iterate (d : ℕ) (t : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => iterate d t j + (t - iterate d t j ^ d) * (d:ℚ)⁻¹

def powerCost (B : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => productCost (powerCost B k) B

def stepCost (B d H : ℕ) := H + productCost (B + powerCost H d) (3^d)
def iterationCost (B d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => stepCost B d (iterationCost B d j)

variable {f : ℕ → ℚ} {B d : ℕ} {z e : ℝ} {t : ℚ}

theorem series_pow (hf : Series B f) (k : ℕ) :
    Series (powerCost B k) (fun n ↦ (f n)^k) := by
  induction k with
  | zero => simpa only [powerCost,pow_zero] using series_const (box_one (le_refl 1))
  | succ k ih =>
    simp only [powerCost,pow_succ]
    exact ih.mul hf

theorem series_iterate (hf : Series B f) (d j : ℕ) :
    Series (iterationCost B d j) (fun n ↦ iterate d (f n) j) := by
  have hd : Box (3^d) (d:ℚ)⁻¹ := by
    apply of_height
    rw [absLogHeight₁_inv,absLogHeight₁_natCast]
    exact Real.log_le_self (by positivity)
  induction j with
  | zero => exact series_const (box_one (le_refl 1))
  | succ j ih =>
    exact ih.add ((hf.sub (series_pow ih d)).mul (series_const hd))

theorem iteration_error (hd : 0 < d) (ht : z^d = (t:ℝ))
    (hz : |z-1| ≤ e) (he : 2*e ≤ 1) (hc : 4^d * e ≤ 1) (j : ℕ) :
    |z-(iterate d t j : ℝ)| ≤ e * (4^d*e)^j := by
  have h0 := (abs_nonneg _).trans hz
  induction j with
  | zero => simpa only [iterate,Rat.cast_one,pow_zero,mul_one] using hz
  | succ j ih =>
    let y := (iterate d t j : ℝ)
    have hy : |y-1| ≤ 2*e := by
      have h1 : |z-y| ≤ e := ih.trans (mul_le_of_le_one_right h0
        (pow_le_one₀ (by positivity) hc))
      rw [abs_sub_comm] at h1
      exact (abs_sub_le y z 1).trans ((add_le_add h1 hz).trans_eq (two_mul e).symm)
    have htay := pow_linear hz hy he d
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hp : (0:ℝ) < d := by exact_mod_cast hd
    rw [iterate,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_inv,
      Rat.cast_natCast,← ht]
    change |z-(y+(z^d-y^d)*(d:ℝ)⁻¹)| ≤ _
    rw [show z-(y+(z^d-y^d)*(d:ℝ)⁻¹) = -((z^d-y^d)-d*(z-y)) / d by field_simp; ring,
      abs_div,abs_neg,abs_of_pos hp]
    calc
      _ ≤ |(z^d-y^d)-d*(z-y)| := div_le_self (abs_nonneg _) h1
      _ ≤ 4^d*e * (e*(4^d*e)^j) := htay.trans (mul_le_mul_of_nonneg_left ih (by positivity))
      _ = _ := by ring

theorem iteration_close {R : ℝ} (hd : 0 < d) (ht : z^d = (t:ℝ)) (hz : |z-1| ≤ e)
    (he : 2*e ≤ 1) (hc : 4^d * e ≤ 1) (j : ℕ) (hr : 0 ≤ R)
    (herr : (4^d*e)^j * R ≤ 1) :
    |z-(iterate d t j : ℝ)| * R ≤ z := by
  have h0 := (abs_nonneg _).trans hz
  refine (mul_le_mul_of_nonneg_right (iteration_error hd ht hz he hc j) hr).trans ?_
  rw [mul_assoc]
  apply (mul_le_of_le_one_right h0 herr).trans
  rw [abs_le] at hz
  linarith

end SparseRat.Power
