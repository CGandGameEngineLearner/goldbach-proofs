import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Chart

noncomputable section
namespace GSQ
open MeasureTheory Set Metric
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv

lemma sphere_area : sphereArea 2 = 4 * Real.pi := by
  unfold sphereArea surfMeasure
  rw [Measure.toSphere_real_apply_univ]
  change (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) *
    (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal = _
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
  ring

lemma chart_area (a : S 2) {R : ℝ} (hR : 0 < R) {f : S 2 → ℝ}
    (hm : Measurable f) (hi : Integrable f (GeoLogCrit.sigma 2)) :
    Integrable (fun p : ℂ => f (chart a R p) * rho R p) ∧
    (∫ p : ℂ, f (chart a R p) * rho R p) = R ^ 2 * ∫ y, f y ∂GeoLogCrit.sigma 2 := by
  have hi' : Integrable f (surfMeasure 2) := integrable_sigma_iff.mp hi
  let H : Ed 2 → ℝ := fun u => f (stereoS a (tangentFrame a) (tangentFrame_ortho a) R⁻¹ u)
    * stereoWeight R⁻¹ u ^ (-2 * ((2 : ℕ) : ℝ))
  have h := stereo_change_of_var_integral (d := 2) le_rfl a (tangentFrame a)
    (tangentFrame_ortho a) (inv_pos.mpr hR) hm hi'
  have he : (fun p : ℂ => f (chart a R p) * rho R p) =
      (fun p : ℂ => H (plane p) * (4 * Real.pi)⁻¹) := by
    funext p
    dsimp only [H, chart, rho]
    rw [chart_weight]
    norm_num
    ring
  rw [he]
  constructor
  · have h₀ : Integrable H volume := h.1
    have h₁ : Integrable (H ∘ plane) volume := plane.measurePreserving.integrable_comp_of_integrable h₀
    exact h₁.mul_const ((4 * Real.pi)⁻¹)
  · have e1 := plane.measurePreserving.integral_comp
      plane.toHomeomorph.measurableEmbedding H
    have e2 : (∫ u, H u) = R ^ 2 * ∫ y, f y ∂surfMeasure 2 := by
      rw [← show R⁻¹ ^ (-((2:ℕ):ℝ)) = R ^ 2 by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_inv]]
      exact h.2.symm
    rw [integral_mul_const, e1, e2]
    change _ = R ^ 2 * ∫ y, f y ∂sigma 2
    rw [integral_sigma f, sphere_area, smul_eq_mul]
    ring

lemma chart_rho (a : S 2) {R : ℝ} (hR : 0 < R) :
    Integrable (rho R) ∧ (∫ p, rho R p) = R ^ 2 := by
  simpa using chart_area a hR (measurable_const (a := (1 : ℝ))) (integrable_const _)

end GSQ
