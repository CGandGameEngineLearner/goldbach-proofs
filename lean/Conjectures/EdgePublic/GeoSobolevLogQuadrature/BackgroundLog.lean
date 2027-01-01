import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Background
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenRho
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Spikes

noncomputable section
namespace GSQ
open GeoLogCrit MeasureTheory Metric Filter

def ambient (R : ℝ) (p : ℂ) : ℝ :=
  R^2 * (Real.log (b R p) + Real.log R + Real.log 2)

lemma background_log {R : ℝ} (hR : 0 < R) (p : ℂ) :
    Integrable (fun q : ℂ => Real.log ‖p-q‖ * rho R q) ∧
    (∫ q : ℂ, Real.log ‖p-q‖ * rho R q) = ambient R p := by
  let a := e0 2
  let H (y : S 2) := Real.log (dist (chart a R p) y) - Real.log (dist (opposite a) y)
  have hm : Measurable H := by unfold H; fun_prop
  have hi : Integrable H (sigma 2) :=
    (sphere_log_int _).sub (sphere_log_int _)
  have hz : (∫ y, H y ∂sigma 2) = 0 := by
    unfold H
    rw [integral_sub (sphere_log_int _) (sphere_log_int _), sphere_log_mean, sphere_log_mean,
      sub_self]
  obtain ⟨hA, hA'⟩ := chart_area a hR hm hi
  obtain ⟨hB, hB'⟩ := chart_rho a hR
  let k := Real.log (b R p) + Real.log R + Real.log 2
  have he : (fun q : ℂ => Real.log ‖p-q‖ * rho R q) =ᵐ[volume]
      (fun q => H (chart a R q) * rho R q + k * rho R q) := by
    filter_upwards [relative_log a hR p] with q hq
    dsimp only [H, k]
    rw [hq]
    ring
  constructor
  · exact (hA.add (hB.const_mul k)).congr he.symm
  · rw [integral_congr_ae he, integral_add hA (hB.const_mul k), hA', hz, integral_const_mul, hB']
    unfold ambient k
    ring

lemma rho_le_one (R : ℝ) (p : ℂ) : rho R p ≤ 1 := by
  have h := one_le_pow₀ (b_ge_one R p) (n := 4)
  exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) h)

def major (R : ℝ) (p u q : ℂ) := ‖u‖ / ‖p-q‖ * rho R q

lemma major_int {R : ℝ} (hR : 0 < R) (p u : ℂ) : Integrable (major R p u) := by
  refine (((spike_trans p).add (Green.rho_int hR)).const_mul ‖u‖).mono' ?_ ?_
  · unfold major
    exact (((measurable_const.div (measurable_const.sub measurable_id).norm).mul
      (Green.contRho R).measurable)).aestronglyMeasurable
  filter_upwards with q
  change ‖major R p u q‖ ≤ ‖u‖ * (spike (q-p) + rho R q)
  have hr := rho_pos R q
  unfold major
  rw [Real.norm_of_nonneg (by positivity), norm_sub_rev p q, div_eq_mul_inv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_or_gt 1 ‖q-p‖ with h|h
  · rw [spike_large h, zero_add]
    exact mul_le_of_le_one_left hr.le (inv_le_one_of_one_le₀ h)
  · rw [spike_small h]
    exact (mul_le_of_le_one_right (by positivity) (rho_le_one _ _)).trans
      (le_add_of_nonneg_right hr.le)

end GSQ
