import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Green

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Metric
open scoped Real

/-- Logarithmic scale derivative of the zonal Laplacian. -/
def dlap (a t : ℝ) := a * ((-2*t + 2*a*(1-t^2)) -
    (-2*a*t + a^2*(1-t^2))*(1-t)) * g a t

lemma dlap_cont (a : ℝ) : Continuous (dlap a) := by unfold dlap g; fun_prop

lemma lap_deriv (a t : ℝ) : HasDerivAt (fun s => lap (a*Real.exp s) t) (dlap a t) 0 := by
  have hx := (Real.hasDerivAt_exp 0).const_mul a
  have h := (((hx.const_mul (-2)).mul_const t).add ((hx.pow 2).mul_const (1-t^2))).mul
    (hx.neg.mul_const (1-t)).exp
  unfold lap dlap g
  convert h using 1
  simp only [Pi.add_apply, Pi.pow_apply, Pi.neg_apply, Real.exp_zero, mul_one]
  ring

private lemma dflux_deriv (a t : ℝ) :
    HasDerivAt (fun t => flux a t * (1-a*(1-t))) (dlap a t) t := by
  have h := (flux_deriv a t).mul ((((hasDerivAt_id' t).const_sub 1).const_mul a).const_sub 1)
  convert h using 1
  unfold flux lap dlap
  ring

lemma dlap_zero (a : ℝ) (w : Y) : (∫ y, dlap a (dot w y) ∂μ) = 0 := by
  rw [radial w (dlap_cont a).continuousOn, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => dflux_deriv a t) ((dlap_cont a).intervalIntegrable _ _)]
  norm_num [flux]

private def maj (a t : ℝ) := a*(2+2*(a*(1-t))^2)*g a t
private def pmaj (a t : ℝ) := (6 + 4*(a*(1-t)) + 2*(a*(1-t))^2)*g a t

private lemma pmaj_deriv (a t : ℝ) : HasDerivAt (pmaj a) (maj a t) t := by
  have d := ((hasDerivAt_id' t).const_sub 1).const_mul a
  have h := (((d.const_mul 4).const_add 6).add ((d.pow 2).const_mul 2)).mul (g_deriv a t)
  unfold pmaj maj
  convert h using 1
  norm_num
  ring

private lemma maj_mass {a : ℝ} (ha : 0 < a) (w : Y) :
    (∫ y, maj a (dot w y) ∂μ) ≤ 3 := by
  have hc : Continuous (maj a) := by unfold maj g; fun_prop
  rw [radial w hc.continuousOn, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => pmaj_deriv a t) (hc.intervalIntegrable _ _)]
  have hp : 0 ≤ pmaj a (-1) := by unfold pmaj g; norm_num; positivity
  rw [show pmaj a 1 = 6 by simp [pmaj,g]]
  linarith

private lemma maj_dom {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc (-1:ℝ) 1) :
    |dlap a t| ≤ dlap a t + 2 * maj a t := by
  have ht1 := sub_nonneg.mpr ht.2
  have hp : 0 ≤ maj a t := by unfold maj g; positivity
  let u := a*(1-t)
  have hu : 0 ≤ u := mul_nonneg ha.le ht1
  have h : 0 ≤ (1-t)*(u-1)^2 + (4+2*t)*u + (1-t) :=
    by linarith only [ht1, mul_nonneg ht1 (sq_nonneg (u-1)),
      mul_nonneg (by linarith [ht.1] : 0 ≤ 4+2*t) hu]
  have hz := mul_nonneg (mul_nonneg ha.le h) (g_pos a t).le
  unfold u at hz
  refine abs_le.mpr ⟨?_,le_add_of_nonneg_right (by positivity)⟩
  unfold dlap maj
  linarith only [hz]

lemma dlap_mass {a : ℝ} (ha : 0 < a) (w : Y) : (∫ y, |dlap a (dot w y)| ∂μ) ≤ 6 := by
  have h1 : Integrable (fun y => dlap a (dot w y)) μ := ci ((dlap_cont a).comp (dot_cont w))
  have h2 : Integrable (fun y => 2 * maj a (dot w y)) μ :=
    (ci ((by unfold maj g; fun_prop : Continuous (maj a)).comp (dot_cont w))).const_mul 2
  refine (integral_mono h1.abs (h1.add h2) (fun y => maj_dom ha (dot_range w y))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, dlap_zero, integral_const_mul]
  linarith [maj_mass ha w]

end GLim.Heat
end
