import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenScale
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenPair

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Metric
open scoped Real

def P (a t : ℝ) := 2*a*g a t
def dP (a t : ℝ) := 2*a*(1-a*(1-t))*g a t

lemma P_cont (a : ℝ) : Continuous (P a) := by unfold P g; fun_prop
lemma dP_cont (a : ℝ) : Continuous (dP a) := by unfold dP g; fun_prop

private def majorR (a t : ℝ) := (2*(a*(1-t))+(a*(1-t))^2)*g a t
private def primR (a t : ℝ) := (4+4*(a*(1-t))+(a*(1-t))^2)*g a t

private lemma majorR_dom {a t : ℝ} (ha : 0 < a) (ht : t ≤ 1) :
    |dP a t + lap a t| ≤ majorR a t := by
  have h1 := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ht)) (g_pos a t).le
  have h2 := mul_nonneg (sq_nonneg (a*(1-t))) (g_pos a t).le
  unfold majorR dP lap
  exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩

private lemma primR_deriv (a t : ℝ) : HasDerivAt (primR a) (a * majorR a t) t := by
  have d := ((hasDerivAt_id' t).const_sub 1).const_mul a
  have h := (((d.const_mul 4).const_add 4).add (d.pow 2)).mul (g_deriv a t)
  unfold primR majorR
  convert h using 1
  norm_num
  ring

lemma residual_mass {a : ℝ} (ha : 0 < a) (w : Y) :
    (∫ y, |dP a (dot w y) + lap a (dot w y)| ∂μ) ≤ 2/a := by
  have hc : Continuous (majorR a) := by unfold majorR g; fun_prop
  have h : Continuous fun y => |dP a (dot w y) + lap a (dot w y)| :=
    (((dP_cont a).comp (dot_cont w)).add ((lap_cont a).comp (dot_cont w))).abs
  have hi : Integrable (fun y => majorR a (dot w y)) μ := ci (hc.comp (dot_cont w))
  refine (integral_mono (ci h) hi (fun y => majorR_dom ha (dot_range w y).2)).trans ?_
  rw [radial w hc.continuousOn, le_div_iff₀ ha]
  have h₀ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc (-1:ℝ) 1) => primR_deriv a t)
    ((hc.intervalIntegrable _ _).const_mul a)
  rw [intervalIntegral.integral_const_mul,show primR a 1 = 4 by simp [primR,g]] at h₀
  have hp : 0 ≤ primR a (-1) := by unfold primR g; norm_num; positivity
  linarith

def mixed (a s t : ℝ) := P a s * dlap a t - (dP a s - P a s)*lap a t

private def pol (a Q d : ℝ) := -2*Q+4*a-a*Q^2 - (3*a+a^2*Q)*d

private lemma mixed_pol (a s t : ℝ) : mixed a s t + mixed a t s =
    2*a^2*Real.exp (-a*(2-(s+t)))*pol a (s+t) ((s-t)^2) := by
  have h : Real.exp (-a*(2-(s+t))) = g a s * g a t := by
    rw [g,g,← Real.exp_add]
    congr 1
    ring
  rw [h]
  unfold mixed P dP lap dlap pol
  ring

private lemma cos_mean (θ : ℝ) : (∫ t in (0:ℝ)..2*π, Real.cos (t-θ)^2) = π := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => Real.cos t ^ 2) θ, integral_cos_sq,
    show 2*π-θ = -θ+2*π by ring,Real.cos_add_two_pi,Real.sin_add_two_pi]
  ring

private lemma diff_sq (x y : Y) (r : ℝ) (hx : dot north x = r/2)
    (hxy : ∀ w, dot w x + dot w y = r*dot north w)
    {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ∃ θ : ℝ, ∀ t, (dot (point z t) x - dot (point z t) y)^2 =
      ((4-r^2)*(1-z^2)) * Real.cos (t-θ)^2 := by
  obtain ⟨θ,he⟩ := polar x
  refine ⟨θ,fun t => ?_⟩
  have hx' := dot_range north x
  rw [hx] at hx' he
  have h : dot (point z t) x - dot (point z t) y =
      2*Real.sqrt (1-(r/2)^2)*Real.sqrt (1-z^2)*Real.cos (t-θ) := by
    have h₁ := hxy (point z t)
    rw [point_z hz] at h₁
    have h₂ : dot (point z t) x = r/2*z + Real.sqrt (1-(r/2)^2)*Real.sqrt (1-z^2)*
        Real.cos (t-θ) := by
      rw [dot_comm,he,dot_points hx' hz]
    linarith
  rw [h,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by nlinarith [hx'.1,hx'.2]),
    Real.sq_sqrt (by nlinarith [hz.1,hz.2])]
  ring

private def avgPol (a r z : ℝ) :=
  Real.exp (-a*(2-r*z))*pol a (r*z) ((4-r^2)*(1-z^2)/2)

private lemma circle_mixed (a r : ℝ) (x y : Y) (hx : dot north x = r/2)
    (hxy : ∀ w, dot w x + dot w y = r*dot north w)
    {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    (∫ t in (0:ℝ)..2*π,
      mixed a (dot (point z t) x) (dot (point z t) y) +
      mixed a (dot (point z t) y) (dot (point z t) x)) = 4*π*a^2*avgPol a r z := by
  obtain ⟨θ,he⟩ := diff_sq x y r hx hxy hz
  have hi : Continuous (fun t => Real.cos (t-θ)^2) := by fun_prop
  simp_rw [mixed_pol, hxy,point_z hz,he,pol]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const
    (((hi.intervalIntegrable _ _).const_mul _).const_mul _),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,cos_mean,
    smul_eq_mul]
  unfold avgPol pol
  ring

private def primitivePol (a r z : ℝ) :=
  (1-z^2)*(r-a*(4-r^2)/2*z)*Real.exp (-a*(2-r*z))

private lemma primitivePol_deriv (a r z : ℝ) :
    HasDerivAt (primitivePol a r) (avgPol a r z) z := by
  have d := hasDerivAt_id' z
  have h1 := (d.pow 2).const_sub 1
  have h2 := (d.const_mul (a*(4-r^2)/2)).const_sub r
  have h3 := (((d.const_mul r).const_sub 2).const_mul (-a)).exp
  unfold primitivePol avgPol pol
  convert (h1.mul h2).mul h3 using 1
  norm_num
  ring

private lemma mixed_north (a r : ℝ) (x y : Y) (hx : dot north x = r/2)
    (hxy : ∀ w, dot w x + dot w y = r*dot north w) :
    (∫ w, mixed a (dot w x) (dot w y) + mixed a (dot w y) (dot w x) ∂μ) = 0 := by
  let f (w : Y) := mixed a (dot w x) (dot w y) + mixed a (dot w y) (dot w x)
  have hc : Continuous f := by unfold f mixed P dP dlap lap g dot; fun_prop
  have h : (∫ z in (-1:ℝ)..1, ∫ t in (0:ℝ)..2*π, f (point z t)) =
      ∫ z in (-1:ℝ)..1, 4*π*a^2*avgPol a r z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hz
    exact circle_mixed a r x y hx hxy hz
  have hp : Continuous (avgPol a r) := by unfold avgPol pol; fun_prop
  change (∫ w, f w ∂μ) = 0
  rw [polar_int hc.measurable (ci hc),h,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => primitivePol_deriv a r z)
      (hp.intervalIntegrable _ _)]
  norm_num [primitivePol]

private lemma bisector (x y : Y) :
    ∃ (b : Y) (r : ℝ), dot b x = r/2 ∧ ∀ w, dot w x + dot w y = r*dot b w := by
  by_cases h : x.val + y.val = 0
  · obtain ⟨T,he⟩ := transitive (point 0 0) x
    refine ⟨sphereIsoEquiv T north,0,?_,?_⟩
    · rw [←he,dot_iso,point_z (by constructor <;> norm_num),zero_div]
    intro w
    rw [dot,dot,← inner_add_right,h,inner_zero_right,zero_mul]
  let r := ‖x.val + y.val‖
  have hr : 0 < r := norm_pos_iff.mpr h
  have hn : ‖r⁻¹ • (x.val + y.val)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ hr.ne'
  let b : Y := ⟨r⁻¹ • (x.val + y.val),mem_sphere_zero_iff_norm.mpr hn⟩
  have hb (w : Y) : dot w x + dot w y = r * dot b w := by
    rw [dot_comm b w]
    change _ = r*inner ℝ w.val (r⁻¹ • (x.val + y.val))
    rw [real_inner_smul_right, mul_inv_cancel_left₀ hr.ne',inner_add_right]
    rfl
  refine ⟨b,r,?_,hb⟩
  apply mul_left_cancel₀ hr.ne'
  rw [← hb x,dot_self]
  have hs : r^2 = 2+2*dot x y := sum_norm_sq x y
  linarith

theorem mixed_zero (a : ℝ) (x y : Y) :
    (∫ w, mixed a (dot w x) (dot w y) + mixed a (dot w y) (dot w x) ∂μ) = 0 := by
  obtain ⟨b,r,hb,he⟩ := bisector x y
  obtain ⟨T,rfl⟩ := transitive north b
  obtain ⟨x,rfl⟩ := (sphereIsoEquiv T).surjective x
  obtain ⟨y,rfl⟩ := (sphereIsoEquiv T).surjective y
  rw [dot_iso] at hb
  rw [← (invariant T).integral_comp' (fun w =>
    mixed a (dot w (sphereIsoEquiv T x)) (dot w (sphereIsoEquiv T y)) +
    mixed a (dot w (sphereIsoEquiv T y)) (dot w (sphereIsoEquiv T x)))]
  simp_rw [dot_iso]
  refine mixed_north a r x y hb (fun w => ?_)
  simpa only [dot_iso] using he (sphereIsoEquiv T w)

end GLim.Heat
end
