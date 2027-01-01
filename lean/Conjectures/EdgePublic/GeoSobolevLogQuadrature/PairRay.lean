import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PairAlgebra
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.RayIntegral

noncomputable section
namespace GSQ
open MeasureTheory Set Filter Metric

lemma spike_meas : Measurable spike := by
  unfold spike
  exact measurable_norm.inv.indicator measurableSet_ball

lemma spike_prod {R : ℝ} (hR : 0 < R) :
    Integrable (fun z : ℂ × ℂ => spike (z.1-z.2) * rho R z.1) (volume.prod volume) := by
  refine (integrable_prod_iff
    (((spike_meas.comp (measurable_fst.sub measurable_snd)).mul
      ((Green.contRho R).measurable.comp measurable_fst)).aestronglyMeasurable)).mpr ?_
  constructor
  · exact Eventually.of_forall fun x => (spike_int.comp_sub_left x).mul_const (rho R x)
  · have he (p q : ℂ) : ‖spike (p-q) * rho R p‖ = spike (p-q) * rho R p :=
      Real.norm_of_nonneg (mul_nonneg (spike_nn _) (rho_pos _ _).le)
    change Integrable (fun p : ℂ => ∫ q : ℂ, ‖spike (p-q) * rho R p‖) volume
    simp only [he, integral_mul_const, integral_sub_left_eq_self]
    exact (Green.rho_int hR).const_mul (∫ q, spike q)

def motion (v : ℂ → ℂ) (p q : ℂ) : ℝ := ray p (v p) q

lemma motion_bound {R : ℝ} {v : ℂ → ℂ} {B : ℝ} (hv : ∀ z, ‖v z‖ ≤ B) (p q y : ℂ) :
    ‖motion v p q * rho R y‖ ≤ B * (spike (p-q) + rho R y) := by
  have hr := rho_pos R y
  rw [motion, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_right (ray_abs p (v p) q) hr.le).trans
  rw [div_eq_mul_inv, mul_assoc]
  refine mul_le_mul (hv p) ?_ (by positivity) ((norm_nonneg _).trans (hv p))
  rcases le_or_gt 1 ‖p-q‖ with h|h
  · rw [spike_large h, zero_add]
    exact mul_le_of_le_one_left hr.le (inv_le_one_of_one_le₀ h)
  · rw [spike_small h]
    exact (mul_le_of_le_one_right (by positivity) (rho_le_one _ _)).trans
      (le_add_of_nonneg_right hr.le)

lemma motion_meas {v : ℂ → ℂ} (hv : Continuous v) :
    Measurable (Function.uncurry (motion v)) := by
  unfold motion ray Function.uncurry
  exact ((continuous_fst.sub continuous_snd).inner (hv.comp continuous_fst)).measurable.div
    ((continuous_fst.sub continuous_snd).norm.pow 2).measurable

lemma motion_ok {R : ℝ} (hR : 0 < R) {v : ℂ → ℂ} (hc : Continuous v)
    {B : ℝ} (hv : ∀ z, ‖v z‖ ≤ B) : PairOK R (motion v) := by
  have hm := motion_meas hc
  have hr := (Green.contRho R).measurable
  constructor
  · exact fun p => ray_int hR p (v p)
  · intro q
    refine (((spike_trans q).add (Green.rho_int hR)).const_mul B).mono' ?_ ?_
    · exact ((hm.comp (measurable_id.prodMk measurable_const)).mul hr).aestronglyMeasurable
    exact Eventually.of_forall fun p => motion_bound hv p q p
  · have hi := (Green.rho_int hR).mul_prod (Green.rho_int hR)
    refine (((spike_prod hR).add hi).const_mul B).mono' ?_ ?_
    · exact ((hm.mul (hr.comp measurable_snd)).mul (hr.comp measurable_fst)).aestronglyMeasurable
    filter_upwards with z
    change ‖motion v z.1 z.2 * rho R z.2 * rho R z.1‖ ≤
      B * (spike (z.1-z.2) * rho R z.1 + rho R z.1 * rho R z.2)
    rw [norm_mul, Real.norm_of_nonneg (rho_pos R z.1).le, mul_comm (rho R z.1) (rho R z.2),
      ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (motion_bound hv z.1 z.2 z.2) (rho_pos R z.1).le

end GSQ
