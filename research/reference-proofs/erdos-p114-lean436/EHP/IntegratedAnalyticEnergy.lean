module

public import EHP.IntegratedAnalyticGrowth

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory Filter
open scoped Topology ENNReal

namespace EHP

/-- Parameter variation of an integrated square norm follows by applying
the scalar analytic estimate before Tonelli. No Hilbert-space
holomorphy is taken as an additional assumption. -/
theorem integrated_analytic_energy_growth {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (H : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => H x β))
    (β : ℂ) (hβ : ‖β‖ < r) :
    (∫⁻ x, ENNReal.ofReal (‖H x β‖ ^ 2) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (‖H x 0‖ ^ 2) ∂μ) +
      ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r)) *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x,
            ENNReal.ofReal (‖H x (circleMap 0 r θ)‖ ^ 2) ∂μ) := by
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply closedBall_subset_ball hrR
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hcont (x : X) : Continuous (fun θ => H x (circleMap 0 r θ)) :=
    (ha x).continuousOn.comp_continuous (continuous_circleMap 0 r) hcircle
  have hjoint : Measurable (Function.uncurry (fun θ x => H x (circleMap 0 r θ))) :=
    measurable_uncurry_of_continuous_of_measurable hcont (fun θ => hm _ (hcircle θ))
  let e := seriesPerturbationFactor (‖β‖ / r)
  have he : 0 ≤ e := seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hr.le)
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self (hr.trans hrR)
  have hpoint (x : X) : ENNReal.ofReal (‖H x β‖ ^ 2) ≤
      ENNReal.ofReal (‖H x 0‖ ^ 2) + ENNReal.ofReal e *
        ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖H x (circleMap 0 r θ)‖ ^ 2)) := by
    have hb := analytic_square_norm_change_le_mean (H x) r hr
      ((ha x).mono (closedBall_subset_ball hrR)) β hβ
    have hmean := ofReal_circleAverage_norm (fun w => H x w ^ 2) r ((hcont x).pow 2)
    simp only [norm_pow] at hmean
    have hnon : 0 ≤ Real.circleAverage (fun w => ‖H x w‖ ^ 2) 0 r :=
      Real.circleAverage_nonneg_of_nonneg fun w _ => sq_nonneg _
    rw [← hmean, ← ENNReal.ofReal_mul he,
      ← ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg he hnon)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [e]
    linarith
  calc
    (∫⁻ x, ENNReal.ofReal (‖H x β‖ ^ 2) ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal (‖H x 0‖ ^ 2) + ENNReal.ofReal e *
          ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖H x (circleMap 0 r θ)‖ ^ 2)) ∂μ :=
      lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_add_left (((hm 0 h0).norm.pow_const 2).ennreal_ofReal),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ (by
          exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos))),
        lintegral_lintegral_swap
          ((hjoint.comp measurable_swap).norm.pow_const 2).ennreal_ofReal.aemeasurable]

end EHP
