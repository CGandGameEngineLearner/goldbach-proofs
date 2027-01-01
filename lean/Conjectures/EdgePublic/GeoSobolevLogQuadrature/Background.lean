import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ChartMeasure
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ChartEnergy

noncomputable section
namespace GSQ
open GeoLogCrit MeasureTheory Set Filter Metric

def logCos (u : ℝ) := Real.log (2*(1-u)) / 2

lemma logCos_meas : Measurable logCos := by unfold logCos; fun_prop

lemma logCos_int : Integrable logCos GCV.seg := by
  have hm : AnalyticOnNhd ℝ (fun u : ℝ => 2*(1-u)) (uIcc (-1) 1) := by
    intro x _
    exact analyticAt_const.mul (analyticAt_const.sub analyticAt_id)
  have h : IntervalIntegrable logCos volume (-1) 1 :=
    hm.meromorphicOn.intervalIntegrable_log.div_const 2
  rw [GCV.seg, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp h

lemma logCos_eq (x y : S 2) : logCos (GCV.dot x y) = Real.log (dist x y) := by
  rw [logCos, GCV.dot_dist, show 2*(1-(1-dist x y^2/2)) = dist x y^2 by ring,
    Real.log_pow]
  norm_num

lemma sphere_log_int (x : S 2) :
    Integrable (fun y : S 2 => Real.log (dist x y)) (sigma 2) := by
  have hi : Integrable logCos (Measure.map (GCV.dot x) (sigma 2)) := by
    rw [GCV.map_dot]
    exact logCos_int
  simpa only [Function.comp_def, logCos_eq] using
    hi.comp_aemeasurable (GCV.dot_cont x).measurable.aemeasurable

lemma sphere_log_mean (x : S 2) :
    (∫ y, Real.log (dist x y) ∂sigma 2) = GCV.mean logCos := by
  simpa only [logCos_eq] using GCV.dot_mean x logCos logCos_meas

def opposite (a : S 2) : S 2 :=
  ⟨-a.val, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp a.property])⟩

lemma chart_opposite (a : S 2) (R : ℝ) (p : ℂ) :
    dist (opposite a) (chart a R p) = 2 / b R p := by
  have hc : GCV.dot (opposite a) (chart a R p) = - GCV.dot (chart a R p) a := by
    rw [GCV.dot_comm]
    exact inner_neg_right _ _
  rw [GCV.dot_dist, chart_dot] at hc
  have hb := b_pos R p
  have he := b_sq R p
  have hpos : 0 < 1 + ‖p‖^2 / (4*R^2) := by positivity
  apply (sq_eq_sq₀ dist_nonneg (by positivity : (0:ℝ) ≤ 2 / b R p)).mp
  rw [div_pow, he]
  field_simp at hc ⊢
  nlinarith

lemma relative_log (a : S 2) {R : ℝ} (hR : 0 < R) (p : ℂ) :
    ∀ᵐ q : ℂ, Real.log (dist (chart a R p) (chart a R q)) -
      Real.log (dist (opposite a) (chart a R q)) =
      Real.log ‖p-q‖ - (Real.log (b R p) + Real.log R + Real.log 2) := by
  have hn : ∀ᵐ q : ℂ, q ≠ p := by simp [ae_iff]
  filter_upwards [hn] with q hq
  rw [chart_log a hR (Ne.symm hq), chart_opposite,
    Real.log_div (by norm_num) (b_pos R q).ne']
  ring

end GSQ
