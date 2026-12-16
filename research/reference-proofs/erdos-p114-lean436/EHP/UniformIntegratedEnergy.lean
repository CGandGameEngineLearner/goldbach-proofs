module

public import EHP.IntegratedAnalyticEnergy
public import EHP.Deformation.BoundedTargetLimit

@[expose] public section

noncomputable section

open Complex Set Metric MeasureTheory Filter
open scoped Topology ENNReal

namespace EHP

theorem integrated_energy_growth_of_uniform_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (H : X → ℂ → ℂ) (R r B : ℝ)
    (hr : 0 < r) (hrR : r < R) (_hB : 0 ≤ B)
    (ha : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => H x β))
    (hbound : ∀ β ∈ ball (0 : ℂ) R,
      (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤ ENNReal.ofReal B)
    (β : ℂ) (hβ : ‖β‖ < r) :
    (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (‖H x 0‖^2) ∂μ) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖/r)*B) := by
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) R := by
    apply closedBall_subset_ball hrR
    exact sphere_subset_closedBall (by simpa only [abs_of_pos hr] using
      (circleMap_mem_sphere' (0 : ℂ) r θ))
  have hmean : (ENNReal.ofReal (2*Real.pi))⁻¹ *
      (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ x, ENNReal.ofReal (‖H x (circleMap 0 r θ)‖^2) ∂μ) ≤
        ENNReal.ofReal B := by
    calc
      _ ≤ (ENNReal.ofReal (2*Real.pi))⁻¹ *
          ∫⁻ θ in Ioc 0 (2*Real.pi), ENNReal.ofReal B := by
        gcongr
        exact hbound _ (hcircle _)
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
        rw [mul_left_comm, ENNReal.inv_mul_cancel
          (ne_of_gt (ENNReal.ofReal_pos.mpr Real.two_pi_pos)) ENNReal.ofReal_ne_top, mul_one]
  have hg := integrated_analytic_energy_growth μ H R r hr hrR ha hm β hβ
  have he : 0 ≤ seriesPerturbationFactor (‖β‖/r) :=
    seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hr.le)
  exact hg.trans (by
    rw [ENNReal.ofReal_mul he]
    gcongr)

/-- Uniform square-integral control gives a variation estimate up to
the radius of the open parameter disk. -/
theorem integrated_energy_growth_open_disk {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (H : X → ℂ → ℂ) (R B : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B)
    (ha : ∀ x, AnalyticOnNhd ℂ (H x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => H x β))
    (hbound : ∀ β ∈ ball (0 : ℂ) R,
      (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤ ENNReal.ofReal B)
    (β : ℂ) (hβ : ‖β‖ < R) :
    (∫⁻ x, ENNReal.ofReal (‖H x β‖^2) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (‖H x 0‖^2) ∂μ) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖/R)*B) := by
  have hq0 : 0 ≤ ‖β‖/R := div_nonneg (norm_nonneg _) hR.le
  have hq1 : ‖β‖/R < 1 := (div_lt_one hR).mpr hβ
  have hc : ContinuousAt (fun r : ℝ => seriesPerturbationFactor (‖β‖/r)*B) R :=
    ((continuousAt_seriesPerturbationFactor _ hq0 hq1).comp
      (continuousAt_const.div continuousAt_id hR.ne')).mul continuousAt_const
  apply ge_of_tendsto ((tendsto_const_nhds.add (ENNReal.tendsto_ofReal hc.tendsto)).mono_left
    (nhdsWithin_le_nhds : 𝓝[<] R ≤ 𝓝 R))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hR).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hβ).filter_mono nhdsWithin_le_nhds] with r hr hr0 hβr
  exact integrated_energy_growth_of_uniform_bound μ H R r B hr0 hr hB ha hm hbound β hβr

end EHP
