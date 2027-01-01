import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenTail

noncomputable section
namespace GSQ
open Set MeasureTheory Filter Topology Real

lemma green_local_log : LocallyIntegrable (fun z : ℂ => Real.log ‖z‖) volume := by
  have hi : LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) ?_ ?_ ?_ (by fun_prop)
    · norm_num
    · norm_num
    · exact ae_of_all _ fun z => by simp [Real.rpow_neg_one]
  have he : (fun z : ℂ => Real.log ‖z‖) =
      (fun z : ℂ => (‖z‖ * Real.log ‖z‖) * ‖z‖⁻¹) := by
    funext z
    by_cases hz : z = 0
    · simp [hz]
    · field_simp
  rw [he]
  exact hi.continuous_mul continuous_norm.mul_log

lemma green_log_integrable {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h)
    (hl : HasCompactSupport (lap h)) (c : ℂ) :
    Integrable (fun z => Real.log ‖z - c‖ * lap h z) := by
  have ht : HasCompactSupport (fun z : ℂ => lap h (c + z)) :=
    hl.comp_homeomorph (Homeomorph.addLeft c)
  have hc : Continuous (fun z : ℂ => lap h (c + z)) :=
    (lap_cont hh).comp (continuous_const.add continuous_id)
  have hi := green_local_log.integrable_smul_right_of_hasCompactSupport hc ht
  refine (measurePreserving_add_left volume c).integrable_comp ?_ |>.mp ?_
  · exact (((continuous_id.sub continuous_const).norm.measurable.log).mul
      (lap_cont hh).measurable).aestronglyMeasurable
  · simpa only [Function.comp_def,add_sub_cancel_left,smul_eq_mul] using hi

namespace Green

lemma annulus_ae (c : ℂ) :
    AECover volume atTop (fun r : ℝ => annulus c r⁻¹ r) := by
  refine ⟨?_,fun _ => measurable_annulus _ _ _⟩
  filter_upwards [Measure.ae_ne volume c] with z hz
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  filter_upwards [tendsto_inv_atTop_zero.eventually (gt_mem_nhds hpos),
    eventually_gt_atTop ‖z-c‖] with r hr hrr
  exact ⟨hr,hrr⟩

lemma inv_ann {r : ℝ} (hr : 1 ≤ r) : 0 < r⁻¹ ∧ r⁻¹ ≤ r := by
  have hp := zero_lt_one.trans_le hr
  exact ⟨inv_pos.mpr hp,(inv_le_one_of_one_le₀ hr).trans hr⟩

lemma log_flux_cont {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) (c : ℂ) :
    Continuous (fun r => Real.log r * flux h c r) := by
  let P := fun r θ => grad h (pt c r θ) (e θ)
  have he : Continuous e := continuous_iff_continuousAt.mpr fun θ => (e_deriv θ).continuousAt
  have hP : Continuous (fun r => ∫ θ in (-Real.pi)..Real.pi, P r θ) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((grad_diff hh).continuous.comp (pt_cont c).continuous).clm_apply (he.comp continuous_snd)
  have hrewrite : (fun r => Real.log r * flux h c r) =
      fun r => (r * Real.log r) * ∫ θ in (-Real.pi)..Real.pi, P r θ := by
    funext r
    simp only [flux, intervalIntegral.integral_const_mul, P]
    ring
  rw [hrewrite]
  exact Real.continuous_mul_log.mul hP

end Green

open Green

theorem green_zero {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h)
    (hz : Tendsto h (cocompact ℂ) (𝓝 0)) (hl : HasCompactSupport (lap h)) :
    (∫ z : ℂ, lap h z) = 0 := by
  refine (annulus_ae 0).integral_eq_of_tendsto 0 ((lap_cont hh).integrable_of_hasCompactSupport hl) ?_
  have hu : Tendsto (fun r : ℝ => -flux h 0 r⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,flux_zero,neg_zero] using
      ((flux_cont hh 0).continuousAt.tendsto.comp tendsto_inv_atTop_zero).neg
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), flux_tail hh hl hz 0] with r hr htail
  rw [annulus_plain hh 0 (inv_ann hr).1 (inv_ann hr).2, htail.1, zero_sub]

theorem green_log {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h)
    (hz : Tendsto h (cocompact ℂ) (𝓝 0)) (hl : HasCompactSupport (lap h)) (c : ℂ) :
    (∫ z : ℂ, Real.log ‖z - c‖ * lap h z) = 2 * Real.pi * h c := by
  refine (annulus_ae c).integral_eq_of_tendsto _ (green_log_integrable hh hl c) ?_
  have hu : Tendsto (fun r : ℝ => avg h c r⁻¹ - Real.log r⁻¹ * flux h c r⁻¹)
      atTop (𝓝 (2 * Real.pi * h c)) := by
    simpa only [Function.comp_def,Pi.sub_apply,avg_zero,flux_zero,mul_zero,sub_zero] using
      (((avg_cont hh.continuous c).sub (log_flux_cont hh c)).continuousAt.tendsto.comp
        tendsto_inv_atTop_zero)
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),flux_tail hh hl hz c] with r hr htail
  rw [annulus_log hh c (inv_ann hr).1 (inv_ann hr).2,htail.1,htail.2]
  ring

end GSQ
