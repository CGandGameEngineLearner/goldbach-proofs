import Mathlib

open Finset

namespace PathB

theorem penalty {ι : Type} (J : Finset ι) (W : ℝ) (hw : 0 < W) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ d : ι → ℝ,
      (∑ z ∈ J, |d z|) + c * (2*W - ∑ z ∈ J, (d z)^2) ≤ Real.sqrt (2*(J.card : ℝ)*W) := by
  by_cases hJ : J = ∅
  · subst J
    exact ⟨0, le_rfl, by simp⟩
  have hj : 0 < J.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hJ)
  let r := Real.sqrt (2*(J.card : ℝ)*W)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = 2*(J.card : ℝ)*W := Real.sq_sqrt (by positivity)
  refine ⟨r / (4*W), by positivity, fun d => ?_⟩
  have h := sum_le_sum (s := J) (fun z _ =>
    show 4*W*r*|d z| ≤ r^2*(d z)^2 + (2*W)^2 by
      have hsq := sq_nonneg (r * |d z| - 2*W)
      rw [sub_sq, mul_pow, sq_abs] at hsq
      linarith)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  change _ ≤ r
  apply le_of_mul_le_mul_left _ hr
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * (2*W)) hr2]

end PathB
