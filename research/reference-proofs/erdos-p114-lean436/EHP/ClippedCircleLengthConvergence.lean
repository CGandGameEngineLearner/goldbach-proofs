module

public import EHP.ClippedCircleCountConvergence
public import EHP.CroftonLengthConvergence

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace EHP

theorem clippedCircle_zero_crofton (p : ℂ[X]) (hn : 0 < p.natDegree)
    (a : ℂ) (ha : a ≠ 0) (R : ℝ) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      curveIntersectionCount (clippedCircleInverse p a 0 R) θ h) =
        2 * μH[1] (clippedCircleInverse p a 0 R) := by
  apply crofton_polynomial_real_subset (C a * p)
  · rwa [natDegree_C_mul ha]
  · exact (isClosed_clippedCircleInverse p a 0 R).measurableSet
  · intro z hz
    simp only [eval_mul, eval_C]
    have H := hz.1
    change (0 : ℝ) * ‖p.eval z‖ ^ 2 = 2 * (a * p.eval z).im at H
    linarith

/-- The bounded-target part of the circle-to-line limit. No assumption
on the critical values or on their multiplicities is required here. -/
theorem tendsto_clippedCircle_length
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (hA : ∀ k, ‖A k‖ = 1) (ha : ‖a‖ = 1)
    (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun k => μH[1] (clippedCircleInverse (P k) (A k) (T k) R)) atTop
      (𝓝 (μH[1] (clippedCircleInverse p a 0 R))) := by
  obtain ⟨B, _, hbound, hboundp⟩ := exists_uniform_sublevel_bound P p p.natDegree
    hn hp rfl hP hd hc R hR
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hn
  apply tendsto_length_of_crofton_counts
    (fun k => clippedCircleInverse (P k) (A k) (T k) R)
    (clippedCircleInverse p a 0 R) B (2 * p.natDegree)
    (ENNReal.mul_ne_top (by norm_num) (by simp))
  · intro k z hz
    simpa only [mem_closedBall, dist_zero_right] using (hbound k z hz.2).le
  · intro z hz
    simpa only [mem_closedBall, dist_zero_right] using (hboundp z hz.2).le
  · intro k θ h
    simpa only [hd k] using clippedCircle_count_le (P k) (hP k) (hnP k)
      (A k) (T k) R θ h (hT k) hR
  · intro k
    exact (clippedCircle_projection_measurability (P k) (hnP k) (A k)
      (hA k) (T k) R (hT k)).1
  · intro k
    exact (clippedCircle_projection_measurability (P k) (hnP k) (A k)
      (hA k) (T k) R (hT k)).2
  · intro θ
    filter_upwards [ae_eventually_clippedCircle_count_eq P p hp hn hP hd hc A a ha haT
      T hT hTlim R hR θ] with h hh
    exact (tendsto_congr' hh).mpr tendsto_const_nhds
  · intro k
    exact clippedCircle_crofton (P k) (hnP k) (A k) (hA k) (T k) R (hT k)
  · exact clippedCircle_zero_crofton p hn a (by intro he; simp [he] at ha) R

end EHP
