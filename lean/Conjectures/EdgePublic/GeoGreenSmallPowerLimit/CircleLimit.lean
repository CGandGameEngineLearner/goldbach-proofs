import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PeakNet
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenTranslate

noncomputable section
namespace GLim.Tri
open MeasureTheory Filter Topology Set Real UnitAddTorus

def angle (u : ℂ) (t : ℝ) := 2*π/d * (u.re*cos t + u.im*sin t)

lemma angle_cont (u : ℂ) : Continuous (angle u) := by unfold angle; fun_prop

lemma on_phase {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ℝ → G) :
    (∫ t, f t ∂ν) = (2*π)⁻¹ • ∫ t in (0:ℝ)..2*π, f t := by
  rw [ν,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity)]

lemma phase_int {G : Type} [NormedAddCommGroup G] {f : ℝ → G} (hf : Continuous f) :
    Integrable f ν := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self

lemma angle_square (u : ℂ) : (∫ t, angle u t ^ 2 ∂ν) = 2*π*b*‖u‖^2 := by
  have hp : Function.Periodic (fun t => angle u t ^ 2) (2*π) := by
    intro t
    simp [angle,cos_add_two_pi,sin_add_two_pi]
  have he : (∫ t, angle u (t + π/2) ^ 2 ∂ν) = ∫ t, angle u t ^ 2 ∂ν := by
    rw [on_phase,on_phase,intervalIntegral.integral_comp_add_right
      (fun t => angle u t^2) (π/2),zero_add,add_comm (2*π),
      hp.intervalIntegral_add_eq (π/2) 0,zero_add]
  have ht (t : ℝ) : angle u (t + π/2) ^ 2 + angle u t ^ 2 =
      (2*π/d)^2 * ‖u‖^2 := by
    rw [angle,angle,cos_add_pi_div_two,sin_add_pi_div_two,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    linear_combination (2*π/d)^2 * (u.re^2 + u.im^2) * sin_sq_add_cos_sq t
  have h₁ : Integrable (fun t => angle u (t+π/2)^2) ν :=
    phase_int (by unfold angle; fun_prop)
  have h₂ : Integrable (fun t => angle u t^2) ν := phase_int ((angle_cont u).pow 2)
  have hh := integral_add h₁ h₂
  simp only [ht,he,integral_const,probReal_univ,one_smul] at hh
  rw [div_pow,d_sq] at hh
  have hb := bPositive
  field_simp at hh
  linarith

def quotAngle (u : ℂ) (r t : ℝ) := angle u t ^ 2 / 2 * sinc (r*angle u t/2)^2

lemma quot_cont (u : ℂ) : Continuous (Function.uncurry (quotAngle u)) := by
  unfold Function.uncurry quotAngle
  exact (((angle_cont u).comp continuous_snd).pow 2 |>.div_const _).mul
    ((continuous_sinc.comp ((continuous_fst.mul ((angle_cont u).comp continuous_snd)).div_const _)).pow 2)

lemma cos_identity (r x : ℝ) :
    1 - cos (r*x) = r^2 * (x^2/2 * sinc (r*x/2)^2) := by
  have h := cos_two_mul_eq_one_sub (r*x/2)
  rw [show 2*(r*x/2) = r*x by ring] at h
  have e : sinc (r*x/2)*(r*x/2) = sin (r*x/2) := by
    by_cases hz : r*x/2 = 0
    · simp [hz]
    rw [sinc_of_ne_zero hz,div_mul_cancel₀ _ hz]
  rw [h,← e]
  ring

theorem angle_limit (u : ℂ) :
    Tendsto (fun r => ∫ t, quotAngle u r t ∂ν) (𝓝[>] 0) (𝓝 (π*b*‖u‖^2)) := by
  have hc : Continuous (fun r => ∫ t, quotAngle u r t ∂ν) := by
    simp_rw [on_phase,intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
      ← integral_Icc_eq_integral_Ioc]
    exact (continuous_const (y := (2*π)⁻¹)).smul (continuous_parametric_integral_of_continuous (μ := volume) (f := quotAngle u) (quot_cont u)
      isCompact_Icc)
  have h := hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have he : (∫ t, quotAngle u 0 t ∂ν) = π*b*‖u‖^2 := by
    simp only [quotAngle,zero_mul,zero_div,sinc_zero,one_pow,mul_one,integral_div,angle_square]
    ring
  rwa [he] at h

lemma char_circle (n : Fin 2 → ℤ) (r t : ℝ) :
    (mFourier n (translate (circleMap 0 r t))).re =
      cos (r*angle (dual (n 0,n 1)) t) := by
  have hz : (circleMap 0 r t).re = r*cos t := by simp [circleMap,Complex.exp_re]
  have hw : (circleMap 0 r t).im = r*sin t := by simp [circleMap,Complex.exp_im]
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,translate,Matrix.cons_val_zero,
    Matrix.cons_val_one,fourier_coe_apply,Complex.ofReal_one,div_one,← Complex.exp_add,
    hz,hw]
  rw [Complex.exp_re]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero,
    sub_zero,exp_zero]
  congr 1
  simp only [angle,dual,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    mul_zero,zero_mul,one_mul,zero_add,add_zero,sub_zero]
  have hb := bPositive
  have hd := d_pos
  field_simp
  ring

end GLim.Tri
end
