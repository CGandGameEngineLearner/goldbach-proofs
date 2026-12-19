module

public import EHP.HomogenizedPolynomial
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

noncomputable section

open Polynomial Filter Finset
open scoped Topology BigOperators

namespace EHP

def polynomialDiskBound (B : ℂ[X]) (d : ℕ) (R : ℝ) : ℝ :=
  ∑ j ∈ range (d + 1), ‖B.coeff j‖ * R ^ j

theorem polynomialDiskBound_nonneg (B : ℂ[X]) (d : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    0 ≤ polynomialDiskBound B d R := by
  apply sum_nonneg
  intro j _
  positivity

theorem norm_eval_le_polynomialDiskBound (B : ℂ[X]) (d : ℕ) (hB : B.natDegree ≤ d)
    (R : ℝ) (_hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖B.eval z‖ ≤ polynomialDiskBound B d R := by
  rw [eval_eq_sum_range' (by omega : B.natDegree < d + 1) z]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (norm_nonneg _)

theorem norm_eval_sub_le_polynomialDiskBound (A B : ℂ[X]) (d : ℕ)
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖A.eval z - B.eval z‖ ≤ polynomialDiskBound (A - B) d R := by
  rw [← eval_sub]
  exact norm_eval_le_polynomialDiskBound (A - B) d
    ((natDegree_sub_le A B).trans (max_le hA hB)) R hR z hz

theorem norm_sq_difference_le (a b : ℂ) (C e : ℝ)
    (_hC : 0 ≤ C) (he : 0 ≤ e) (hb : ‖b‖ ≤ C) (hab : ‖a - b‖ ≤ e) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ e * (2 * C + e) := by
  have hdiff : |‖a‖ - ‖b‖| ≤ e := (abs_norm_sub_norm_le a b).trans hab
  have ha : ‖a‖ ≤ C + e := by
    have H := (abs_le.mp hdiff).2
    linarith
  calc
    _ = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), ← abs_mul]
      congr 1
      ring
    _ ≤ e * (2 * C + e) := mul_le_mul hdiff (by linarith) (by positivity) he

theorem tendsto_polynomialDiskBound_sub
    (B : ℕ → ℂ[X]) (b : ℂ[X]) (d : ℕ) (R : ℝ)
    (hc : ∀ j, Tendsto (fun k => (B k).coeff j) atTop (𝓝 (b.coeff j))) :
    Tendsto (fun k => polynomialDiskBound (B k - b) d R) atTop (𝓝 0) := by
  have H := tendsto_finsetSum (range (d + 1)) (fun j _ =>
    ((hc j).sub (tendsto_const_nhds (x := b.coeff j))).norm.mul_const (R ^ j))
  simpa only [polynomialDiskBound, coeff_sub, sub_self, norm_zero, zero_mul,
    sum_const_zero] using H

end EHP
