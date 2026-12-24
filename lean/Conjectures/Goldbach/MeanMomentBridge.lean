import Mathlib

/-! Finite mean--moment and short-shift semiprime bridges.
No prime distribution estimate or frozen asymptotic target is assumed proved. -/
namespace MobiusMeanMoment20261213
open scoped BigOperators

variable {ι : Type*}

theorem positive_part_identity (x : ℝ) :
    2 * max x 0 = x + |x| := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right hx', abs_of_nonpos hx']; ring

theorem sum_positive_part_identity (F : Finset ι) (j : ι → ℝ) :
    2 * (∑ i ∈ F, max (j i) 0) = (∑ i ∈ F, j i) + ∑ i ∈ F, |j i| := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => positive_part_identity (j i))

theorem weighted_abs_cauchy (F : Finset ι) (j w : ι → ℝ)
    (hw : ∀ i ∈ F, 0 < w i) :
    (∑ i ∈ F, |j i|)^2 ≤ (∑ i ∈ F, 1 / w i) * ∑ i ∈ F, w i * (j i)^2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
    (fun i hi => le_of_lt (one_div_pos.mpr (hw i hi)))
    (fun i hi => mul_nonneg (le_of_lt (hw i hi)) (sq_nonneg _))
  intro i hi
  have hwi : w i ≠ 0 := ne_of_gt (hw i hi)
  rw [sq_abs]
  field_simp
  exact le_rfl

theorem mean_moment_bound (F : Finset ι) (j w : ι → ℝ)
    (hw : ∀ i ∈ F, 0 < w i) :
    ∑ i ∈ F, max (j i) 0 ≤
      ((∑ i ∈ F, j i) + Real.sqrt ((∑ i ∈ F, 1 / w i) *
        ∑ i ∈ F, w i * (j i)^2)) / 2 := by
  have hab := Real.le_sqrt_of_sq_le (weighted_abs_cauchy F j w hw)
  have hid := sum_positive_part_identity F j
  linarith

theorem shifted_quadratic_majorant (x t : ℝ) (_ht : 0 < t) :
    4 * t * max x 0 ≤ (x + t)^2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    nlinarith [sq_nonneg (x-t)]
  · rw [max_eq_right (le_of_not_ge hx)]
    nlinarith [sq_nonneg (x+t)]

theorem weighted_shifted_majorant (F : Finset ι) (j w : ι → ℝ)
    (t : ℝ) (hw : ∀ i ∈ F, 0 < w i) (ht : 0 < t) :
    4 * t * (∑ i ∈ F, max (j i) 0) ≤
      (∑ i ∈ F, w i * (j i)^2) + 2 * t * (∑ i ∈ F, j i) +
      t^2 * (∑ i ∈ F, 1 / w i) := by
  have hi : ∀ i ∈ F, 4*t*max (j i) 0 ≤ w i*(j i)^2 + 2*t*j i + t^2/w i := by
    intro i hif
    have hwi := hw i hif
    have h := shifted_quadratic_majorant (j i) (t / w i) (div_pos ht hwi)
    have hm := mul_le_mul_of_nonneg_left h (le_of_lt hwi)
    field_simp [ne_of_gt hwi] at hm ⊢
    nlinarith
  have hs := Finset.sum_le_sum hi
  simpa only [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv,
    one_mul, mul_assoc] using hs

theorem shifted_closure_gate (F : Finset ι) (j w a : ι → ℝ)
    (t target : ℝ) (hw : ∀ i ∈ F, 0 < w i) (ht : 0 < t)
    (ha : ∀ i ∈ F, 0 ≤ a i)
    (hbudget : (∑ i ∈ F, w i*(j i)^2) + 2*t*(∑ i ∈ F, j i) +
      t^2*(∑ i ∈ F, 1 / w i) + 4*t*(∑ i ∈ F, a i) < 4*t*target) :
    ∑ i ∈ F, max (j i + a i) 0 < target := by
  have hp := weighted_shifted_majorant F j w t hw ht
  have htail : (∑ i ∈ F, max (j i + a i) 0) ≤
      (∑ i ∈ F, max (j i) 0) + ∑ i ∈ F, a i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    apply max_le
    · have hmax := le_max_left (j i) 0
      linarith
    · exact add_nonneg (le_max_right (j i) 0) (ha i hi)
  have hmul := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 4*t)
  nlinarith

/-- Small product increment forces crossed factor order. -/
theorem semiprime_crossing {s h u v x y : ℕ}
    (hh : h < s) (hv : s < v) (hu : u < x)
    (heq : u*v+h=x*y) : y < v := by
  by_contra hn
  have hy : v ≤ y := Nat.le_of_not_gt hn
  have hu' : u+1 ≤ x := hu
  have hm := Nat.mul_le_mul hu' hy
  nlinarith

end MobiusMeanMoment20261213

theorem Conjectures.Goldbach.MeanMomentBridge :
    (∀ {ι : Type*} (F : Finset ι) (j w a : ι → ℝ) (t target : ℝ), (∀ i ∈ F, 0 < w i) → 0 < t → (∀ i ∈ F, 0 ≤ a i) → ((∑ i ∈ F, w i*(j i)^2) + 2*t*(∑ i ∈ F, j i) + t^2*(∑ i ∈ F, 1 / w i) + 4*t*(∑ i ∈ F, a i) < 4*t*target) → ∑ i ∈ F, max (j i + a i) 0 < target) := by
  intro ι F j w a t target hw ht ha hbudget
  exact MobiusMeanMoment20261213.shifted_closure_gate F j w a t target hw ht ha hbudget
