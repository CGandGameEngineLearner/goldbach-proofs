import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Spinor

noncomputable section
namespace GLim.Power
open MeasureTheory Set Real

variable {p M u : ℝ} {n : ℕ}

def K (p u : ℝ) := (exp (p*u) - 1 - p*u)/p^2
def V (x : Fin n → Y) (y : Y) := log (F x y)
def clip (M : ℝ) (x : Fin n → Y) (y : Y) := max (V x y) (-M)
def energy (p : ℝ) (x : Fin n → Y) := (B p x - 1)/p^2

theorem K_nonneg (p u : ℝ) : 0 ≤ K p u :=
  div_nonneg (by linarith [add_one_le_exp (p*u)]) (sq_nonneg p)

private lemma remainder (a : ℝ) :
    exp a - 1 - a = (∫ t in (0:ℝ)..1, a^2*(1-t)*exp (a*t)) := by
  have hd (t : ℝ) : HasDerivAt (fun s => (1+a*(1-s))*exp (a*s))
      (a^2*(1-t)*exp (a*t)) t := by
    convert (((((hasDerivAt_id' t).const_sub 1).const_mul a).const_add 1).mul
      ((hasDerivAt_id' t).const_mul a).exp) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by exact (by fun_prop : Continuous (fun t : ℝ => a^2*(1-t)*exp (a*t))).intervalIntegrable _ _)]
  simp
  ring

private lemma linarea (a c : ℝ) :
    (∫ t in (0:ℝ)..1, a^2*(1-t)*c) = c*a^2/2 := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_const) ((show Continuous fun t : ℝ => t by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id]
  simp
  ring

private lemma sqarea (a : ℝ) :
    (∫ t in (0:ℝ)..1, a^2*(1-t)*(1-t)) = a^2/3 := by
  have hd (t : ℝ) : HasDerivAt (fun s => -a^2*(1-s)^3/3)
      (a^2*(1-t)*(1-t)) t := by
    convert (((((hasDerivAt_id' t).const_sub 1).pow 3).const_mul (-a^2)).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by exact (by fun_prop : Continuous (fun t : ℝ => a^2*(1-t)*(1-t))).intervalIntegrable _ _)]
  ring

lemma K_upper (hp : 0 < p) (hM : 0 ≤ M) (hu : u ≤ M) :
    K p u ≤ exp (p*M)/2 * u^2 := by
  rw [K, div_le_iff₀ (sq_pos_of_pos hp), remainder,
    show exp (p*M)/2 * u^2 * p^2 = exp (p*M)*(p*u)^2/2 by ring, ← linarea]
  apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp.le) ht.1).trans
      (mul_le_of_le_one_right (by positivity) ht.2))) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2))

private lemma K_floor (hp : 0 < p) (hM : 0 ≤ M) (hu : -M ≤ u) :
    exp (-p*M)/2 * u^2 ≤ K p u := by
  rw [K, le_div_iff₀ (sq_pos_of_pos hp), remainder,
    show exp (-p*M)/2 * u^2 * p^2 = exp (-p*M)*(p*u)^2/2 by ring, ← linarea]
  apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2))
  rw [exp_le_exp, neg_mul, ← mul_neg]
  exact (le_mul_of_le_one_right (mul_nonpos_of_nonneg_of_nonpos hp.le (neg_nonpos.mpr hM)) ht.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hp.le) ht.1)

private lemma K_scale (p : ℝ) (hM : 0 < M) (hu : u ≤ -M) :
    K p (-M) ≤ M / (-u) * K p u := by
  have hn : 0 < -u := by linarith
  have hu0 : u ≠ 0 := by linarith
  have ha : 0 ≤ M/(-u) := by positivity
  have hb : 0 ≤ 1-M/(-u) := sub_nonneg.mpr ((div_le_one hn).mpr (by linarith))
  have hc := convexOn_exp.2 (mem_univ (p*u)) (mem_univ 0) ha hb (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one,
    show M/(-u)*(p*u) = p*(-M) by field_simp] at hc
  rw [K, K, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_sub, mul_sub, mul_one, show M/(-u)*(p*u) = p*(-M) by field_simp]
  linarith

lemma K_lower (hp : 0 < p) (hM : 0 < M) (u : ℝ) :
    exp (-p*M)/2 * (max u (-M))^2 ≤ K p u := by
  rcases le_total (-M) u with h|h
  · rw [max_eq_left h]
    exact K_floor hp hM.le h
  rw [max_eq_right h]
  exact (K_floor hp hM.le le_rfl).trans ((K_scale p hM h).trans
    (mul_le_of_le_one_left (K_nonneg _ _) ((div_le_one (by linarith : 0 < -u)).mpr (by linarith))))

lemma K_tail (hp : 0 < p) (hM : 0 < M) (hpM : p*M ≤ 1) (hu : u ≤ -M) :
    M * |u| / 3 ≤ K p u := by
  have low : M^2/3 ≤ K p (-M) := by
    rw [K, le_div_iff₀ (sq_pos_of_pos hp), remainder,
      show M^2/3*p^2 = (p*(-M))^2/3 by ring, ← sqarea]
    apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2))
    linarith [add_one_le_exp (p*(-M)*t), mul_le_mul_of_nonneg_right hpM ht.1]
  have h := low.trans (K_scale p hM hu)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < -u)] at h
  rw [abs_of_neg (by linarith : u < 0)]
  apply le_of_mul_le_mul_left _ hM
  linarith

lemma K_error (hp : 0 < p) (hM : 0 < M) (hpM : p*M ≤ 1) (u : ℝ) :
    |u - max u (-M)| ≤ 3 / M * K p u := by
  rcases le_total (-M) u with h|h
  · rw [max_eq_left h,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (K_nonneg _ _)
  rw [max_eq_right h,abs_of_nonpos (by linarith : u - -M ≤ 0), div_mul_eq_mul_div, le_div_iff₀ hM]
  have hl := K_tail hp hM hpM h
  rw [abs_of_neg (by linarith : u < 0)] at hl
  nlinarith

lemma K_integrable (hp : 0 < p) (x : Fin n → Y) : Integrable (fun y => K p (V x y)) μ := by
  have hi := (((ci (Fpc hp x)).sub (integrable_const 1)).sub ((log_F_int x).const_mul p)).div_const (p^2)
  refine hi.congr ((Fae x).mono fun y hy => ?_)
  simp only [Pi.sub_apply,K,V,rpow_def_of_pos hy,mul_comm (log (F x y)) p]

theorem energy_eq (hp : 0 < p) (x : Fin n → Y) :
    energy p x = ∫ y, K p (V x y) ∂μ := by
  have he : (fun y => exp (p * V x y)) =ᵐ[μ] fun y => F x y ^ p :=
    (Fae x).mono fun y hy => by simp only [V,rpow_def_of_pos hy,mul_comm p]
  have hi := (ci (Fpc hp x)).congr he.symm
  have hv : Integrable (V x) μ := log_F_int x
  have hi' : Integrable (fun y => exp (p * V x y) - 1) μ := hi.sub (integrable_const 1)
  unfold energy K
  rw [integral_div,integral_sub hi' (hv.const_mul p),
    integral_sub hi (integrable_const _), integral_const_mul, integral_congr_ae he]
  simp [V,log_F_mean,B]

lemma clip_integrable (M : ℝ) (x : Fin n → Y) : Integrable (clip M x) μ :=
  (log_F_int x).sup (integrable_const _)

lemma clip_sq_integrable (hp : 0 < p) (hM : 0 < M) (x : Fin n → Y) :
    Integrable (fun y => clip M x y ^ 2) μ := by
  have h : 0 < exp (-p*M)/2 := by positivity
  apply ((K_integrable hp x).div_const (exp (-p*M)/2)).mono'
    (by unfold clip V; exact (((Fc x).measurable.log.max measurable_const).pow measurable_const).aestronglyMeasurable)
  filter_upwards with y
  rw [Real.norm_of_nonneg (sq_nonneg _),le_div_iff₀ h,mul_comm]
  exact K_lower hp hM _

theorem energy_lower (hp : 0 < p) (hM : 0 < M) (x : Fin n → Y) :
    exp (-p*M)/2 * (∫ y, clip M x y ^ 2 ∂μ) ≤ energy p x := by
  rw [energy_eq hp, ← integral_const_mul]
  exact integral_mono ((clip_sq_integrable hp hM x).const_mul _) (K_integrable hp x)
    (fun y => K_lower hp hM _)

theorem clip_error (hp : 0 < p) (hM : 0 < M) (hpM : p*M ≤ 1) (x : Fin n → Y) :
    (∫ y, |V x y - clip M x y| ∂μ) ≤ 3/M * energy p x := by
  rw [energy_eq hp, ← integral_const_mul]
  exact integral_mono ((log_F_int x).sub (clip_integrable M x)).abs ((K_integrable hp x).const_mul _)
    (fun y => K_error hp hM hpM _)

theorem energy_upper (hp : 0 < p) (hM : 0 ≤ M) (x : Fin n → Y)
    (hu : ∀ᵐ y ∂μ, V x y ≤ M) (hi : Integrable (fun y => V x y ^ 2) μ) :
    energy p x ≤ exp (p*M)/2 * (∫ y, V x y ^ 2 ∂μ) := by
  rw [energy_eq hp, ← integral_const_mul]
  exact integral_mono_ae (K_integrable hp x) (hi.const_mul _) (hu.mono fun _ hy => K_upper hp hM hy)

end GLim.Power
end
