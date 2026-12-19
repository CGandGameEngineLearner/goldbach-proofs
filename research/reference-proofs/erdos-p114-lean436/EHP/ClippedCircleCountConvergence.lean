module

public import EHP.CircleToLineGeometry
public import EHP.PolynomialSublevelBound

@[expose] public section

noncomputable section

open Polynomial Complex Filter Set MeasureTheory Metric
open scoped Topology ENNReal Classical

namespace EHP

/-- Clipped circle intersections stabilize for almost every offset in
every source direction, including at limiting critical target levels. -/
theorem ae_eventually_clippedCircle_count_eq
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (ha : ‖a‖ = 1) (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) :
    ∀ᵐ h : ℝ, ∀ᶠ k in atTop,
      curveIntersectionCount (clippedCircleInverse (P k) (A k) (T k) R) θ h =
        curveIntersectionCount (clippedCircleInverse p a 0 R) θ h := by
  obtain ⟨B, hB, hbound, hboundp⟩ := exists_uniform_sublevel_bound P p p.natDegree
    hn hp rfl hP hd hc R hR
  have ha0 : a ≠ 0 := by intro he; simp [he] at ha
  let u := exp ((θ : ℂ) * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I θ
  let K := closedBall (0 : ℝ) B
  have hinK (q : ℂ[X]) (hb : ∀ z, ‖q.eval z‖ ≤ R → ‖z‖ < B) (h x : ℝ)
      (hx : 0 ≤ (targetDiskSlice q R u h).eval x) : x ∈ interior K := by
    have hv : ‖q.eval (u * ((x : ℂ) + (h : ℂ) * I))‖ ≤ R := by
      rw [targetDiskSlice_eval] at hx
      have H := norm_nonneg (q.eval (u * ((x : ℂ) + (h : ℂ) * I)))
      nlinarith
    apply ball_subset_interior_closedBall
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    have H : |x| ≤ ‖u * ((x : ℂ) + (h : ℂ) * I)‖ := by
      simpa only [norm_mul, hu, one_mul, add_re, ofReal_re, mul_re,
        ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero] using
        abs_re_le_norm ((x : ℂ) + (h : ℂ) * I)
    exact H.trans_lt (hb _ hv)
  filter_upwards [ae_movingCircleSlice_zero_simple p hn a ha0 θ,
    ae_no_line_clipping_boundary p hn a ha R θ] with h hsimple hboundary
  let q := movingCircleSlice p a 0 u h
  let g := targetDiskSlice p R u h
  let Q := fun k => movingCircleSlice (P k) (A k) (T k) u h
  let G := fun k => targetDiskSlice (P k) R u h
  have hq0 : q ≠ 0 := by
    intro he
    have H := hsimple 0 (show q.eval 0 = 0 by rw [he]; simp)
    change q.derivative.eval 0 ≠ 0 at H
    simp [he] at H
  have hns (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  have hstab := eventually_clipped_real_root_count_eq Q G q g (2 * p.natDegree)
    (2 * p.natDegree)
    (fun k => by simpa only [hd k] using (movingCircleSlice_natDegree_le
      (P k) (hP k) (hns k) (A k) (T k) u hu h))
    (movingCircleSlice_natDegree_le p hp hn a 0 u hu h) hq0
    (fun k => by simpa only [hd k] using (targetDiskSlice_natDegree_le
      (P k) (hP k) (hns k) R u hu h))
    (targetDiskSlice_natDegree_le p hp hn R u hu h)
    (fun j => tendsto_movingCircleSlice_coeff P p p.natDegree
      (fun k => (hd k).le) le_rfl hc A a haT T 0 hTlim u h j)
    (fun j => tendsto_targetDiskSlice_coeff P p p.natDegree
      (fun k => (hd k).le) le_rfl hc R u h j)
    K (isCompact_closedBall _ _) (fun x _ hx => hsimple x hx)
    (fun x _ _ hx => hinK p hboundp h x hx) (fun x _ hx hgzero => by
      have hzero : (a * p.eval (u * ((x : ℂ) + (h : ℂ) * I))).im = 0 := by
        change (movingCircleSlice p a 0 u h).eval x = 0 at hx
        rw [movingCircleSlice_eval] at hx
        nlinarith
      apply hboundary x hzero
      change (targetDiskSlice p R u h).eval x = 0 at hgzero
      rw [targetDiskSlice_eval] at hgzero
      have H := norm_nonneg (p.eval (u * ((x : ℂ) + (h : ℂ) * I)))
      nlinarith)
  have hfilter (q' : ℝ[X]) (p' : ℂ[X])
      (hb : ∀ z, ‖p'.eval z‖ ≤ R → ‖z‖ < B) :
      realRootsIn q' {x | 0 ≤ (targetDiskSlice p' R u h).eval x} =
        q'.roots.toFinset.filter (fun x => x ∈ K ∧ 0 ≤ (targetDiskSlice p' R u h).eval x) := by
    ext x
    simp only [realRootsIn, Finset.mem_filter, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hg⟩
      exact ⟨hx, interior_subset (hinK p' hb h x hg), hg⟩
    · rintro ⟨hx, _, hg⟩
      exact ⟨hx, hg⟩
  filter_upwards [hstab] with k hk
  rw [clippedCircle_count_eq (P k) (A k) (T k) R θ h hR
      (movingCircleSlice_ne_zero (P k) (hP k) (hns k) (A k) (T k) (hT k) u hu h),
    clippedCircle_count_eq p a 0 R θ h hR hq0,
    hfilter _ (P k) (hbound k), hfilter _ p hboundp]
  exact_mod_cast hk

end EHP
