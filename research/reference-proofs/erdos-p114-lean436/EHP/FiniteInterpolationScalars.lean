module

public import EHP.FiniteParallelInterpolationCounts
public import EHP.IteratedRealSliceInterpolation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
open Finset

namespace EHP

/-- Rational lower bounds for the angular span of the interval as seen
from a height at most its half-length. -/
theorem finite_slice_angle_lower (s H : ℝ) (hH : 0<H) (hHs : H≤s) :
    max (1/2:ℝ) (1-2*H/((157/50)*s)) ≤ (2/Real.pi)*Real.arctan (s/H) := by
  have hs : 0<s := hH.trans_le hHs
  have hp : (157/50:ℝ)<Real.pi := by linarith only [Real.pi_gt_d2]
  have h₁ := Real.arctan_mono ((one_le_div hH).mpr hHs)
  rw [Real.arctan_one] at h₁
  have h₂ := Real.arctan_le_self (div_nonneg hH.le hs.le)
  have hi := Real.arctan_inv_of_pos (div_pos hH hs)
  rw [inv_div] at hi
  apply max_le
  · calc
      (1/2:ℝ) = (2/Real.pi)*(Real.pi/4) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · have ha : Real.pi/2-H/s≤Real.arctan (s/H) := by linarith only [hi,h₂]
    have hq := div_le_div_of_nonneg_left (show 0≤2*H/s by positivity)
      (by norm_num : (0:ℝ)<157/50) hp.le
    calc
      _ ≤ 1-(2*H/s)/Real.pi := by
        rw [show 2*H/((157/50)*s)=(2*H/s)/(157/50) by ring]
        linarith only [hq]
      _ = (2/Real.pi)*(Real.pi/2-H/s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

/-- Coefficients bounded by binomial majorants have a single closed bound
after translation by a height H. The discarded terms are nonnegative. -/
theorem finite_slice_binomial_sum (n m j : ℕ) (hm : m+j≤n) (u H : ℝ) (hu : 0≤u) (hH : 0≤H) :
    (∑ i∈range (m+1), (n.choose i:ℝ)*u^i*((n-i).choose j:ℝ)*H^(n-i-j)) ≤
      (n.choose j:ℝ)*(H+u)^(n-j) := by
  have he (i : ℕ) (hi : i≤n-j) :
      (n.choose i:ℝ)*((n-i).choose j:ℝ)=(n.choose j:ℝ)*((n-j).choose i:ℝ) := by
    have hj : j≤n-i := by omega
    have h := Nat.choose_mul (n:=n) (k:=n-i) (s:=j) hj
    rw [Nat.choose_symm (by omega : i≤n),show n-i-j=n-j-i by omega,
      Nat.choose_symm hi] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ i∈range (n-j+1), (n.choose i:ℝ)*u^i*((n-i).choose j:ℝ)*H^(n-i-j) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intros
      positivity
    _ = _ := by
      rw [add_comm H,add_pow,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i≤n-j := by have := mem_range.mp hi; omega
      have hpow : n-i-j=n-j-i := by omega
      rw [hpow]
      linear_combination u^i*H^(n-j-i)*(he i hi')

theorem admissible_unit_interpolation_blocks (j b : ℕ) :
    admissibleInterpolationBlocks 1 j (List.replicate b 1) := by
  induction b generalizing j with
  | zero => trivial
  | succ b ih =>
    rw [List.replicate_succ]
    exact ⟨by omega,by omega,ih _⟩

end EHP
