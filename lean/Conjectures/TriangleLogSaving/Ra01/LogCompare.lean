import Conjectures.TriangleLogSaving.Ra01.Fiber

/-!
A comparison of the sums of z/(1+z) at every common scale
implies the corresponding comparison of geometric means.
We differentiate along the segment from 1 to z.
-/
namespace RAOne.LB
open Finset Real
noncomputable section
variable {ι : Type} [Fintype ι]

def sat (x : ℝ) := x / (1 + x)
def seg (t z : ℝ) := 1 + t * (z - 1)
def inc (t z : ℝ) := (z - 1) / seg t z
def curve (v : ι → ℝ) (t : ℝ) := ∑ i, log (seg t (v i))
def rate (v : ι → ℝ) (t : ℝ) := ∑ i, inc t (v i)

lemma seg_pos {t z : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : 0 < z) : 0 < seg t z := by
  unfold seg
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  nlinarith [ht.2, mul_pos h hz]

lemma curve_deriv {v : ι → ℝ} (h : ∀ i, 0 < v i) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt (curve v) (rate v t) t := by
  refine HasDerivAt.fun_sum (A := fun i t => log (seg t (v i))) ?_
  intro i _
  have h' : HasDerivAt (fun r => seg r (v i)) (v i - 1) t := by
    simpa [seg] using ((hasDerivAt_id' t).mul_const (v i - 1)).const_add 1
  exact h'.log (seg_pos ht (h i)).ne'

lemma sat_inc {z t : ℝ} (hz : 0 < z) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    sat (t / (1-t) * z) = t + t * (1-t) * inc t z := by
  have h1 := sub_pos.mpr ht.2
  have h2 : 0 < 1 + t / (1-t) * z := by have := ht.1; positivity
  have h3 := seg_pos (Set.Ioo_subset_Icc_self ht) hz
  unfold sat inc
  rw [div_eq_iff h2.ne']
  unfold seg at *
  field_simp
  ring

lemma log_compare (u v : ι → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (h : ∀ c : ℝ, 0 < c → ∑ i, sat (c * u i) ≤ ∑ i, sat (c * v i)) :
    ∑ i, log (u i) ≤ ∑ i, log (v i) := by
  have hc : MonotoneOn (fun t => curve v t - curve u t) (Set.Icc (0:ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => rate v t - rate u t)
      (convex_Icc _ _) (fun t ht => ((curve_deriv hv ht).sub (curve_deriv hu ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((curve_deriv hv (interior_subset ht)).sub
        (curve_deriv hu (interior_subset ht))).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have hp := sub_pos.mpr ht.2
    have ht' := ht.1
    have hh := h (t / (1-t)) (by positivity)
    have hs (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
        ∑ i, sat (t / (1-t) * w i) = ∑ _ : ι, t + t * (1-t) * rate w t := by
      unfold rate
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sat_inc (hw i) ht
    rw [hs _ hu, hs _ hv, add_le_add_iff_left] at hh
    exact sub_nonneg.mpr (le_of_mul_le_mul_left hh (mul_pos ht' hp))
  have he := hc (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [curve, seg, sub_nonneg] using he
end
end RAOne.LB
