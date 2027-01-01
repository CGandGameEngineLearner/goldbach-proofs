import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Basic

noncomputable section
namespace GSQ
open MeasureTheory Metric Set Filter

theorem inv_integrable : IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 1) := by
  refine (integrableOn_fun_norm_addHaar volume (f := fun x : ℝ => x⁻¹)).mpr ?_
  refine (integrableOn_const (C := (1:ℝ)) measure_Ioo_lt_top.ne).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simp [smul_eq_mul, ne_of_gt hx.1]

def spike : ℂ → ℝ := (ball (0:ℂ) 1).indicator (fun z => ‖z‖⁻¹)

lemma spike_nn (p : ℂ) : 0 ≤ spike p := by
  exact indicator_nonneg (fun z _ => by positivity) p

lemma spike_int : Integrable spike :=
  (integrable_indicator_iff measurableSet_ball).mpr inv_integrable

lemma spike_trans (z : ℂ) : Integrable (fun p : ℂ => spike (p - z)) := by
  simpa only [sub_eq_add_neg] using spike_int.comp_add_right (-z)

lemma spike_trans_int (z : ℂ) :
    (∫ p : ℂ, spike (p - z)) = ∫ p : ℂ, spike p := by
  simp only [sub_eq_add_neg]
  exact integral_add_right_eq_self spike (-z)

lemma spike_small {z : ℂ} (hz : ‖z‖ < 1) : spike z = ‖z‖⁻¹ :=
  indicator_of_mem (mem_ball_zero_iff.mpr hz) _

lemma spike_large {z : ℂ} (hz : 1 ≤ ‖z‖) : spike z = 0 :=
  indicator_of_notMem (fun h => (mem_ball_zero_iff.mp h).not_ge hz) _

lemma log_sq_le_spike {z : ℂ} (hz : 0 < ‖z‖) :
    (Real.log (min 1 ‖z‖))^2 ≤ 4 * spike z := by
  rcases le_or_gt 1 ‖z‖ with h|h
  · rw [min_eq_left h, Real.log_one, spike_large h]
    norm_num
  rw [min_eq_right h.le, spike_small h]
  have hu : 0 ≤ -Real.log ‖z‖ / 2 := by linarith [Real.log_nonpos hz.le h.le]
  have hroot := Real.sqrt_pos.mpr (inv_pos.mpr hz)
  have hl := Real.log_le_sub_one_of_pos hroot
  rw [Real.log_sqrt (by positivity), Real.log_inv] at hl
  have hs := pow_le_pow_left₀ hu (show -Real.log ‖z‖ / 2 ≤ Real.sqrt ‖z‖⁻¹ by linarith) 2
  rw [Real.sq_sqrt (by positivity)] at hs
  nlinarith

end GSQ
