module

public import EHP.CubicHalfAngle
public import EHP.RealSquareIntegral

@[expose] public section

noncomputable section

open Real MeasureTheory Set
open scoped ENNReal

namespace EHP

def cubicRayMajorant (c t : ℝ) : ℝ :=
  (1+t^2)⁻¹*cubicComparisonIntegrand (2*c*t/(1+t^2))

theorem cubicRayMajorant_expansion (c t : ℝ)
    (hm : 0<1+t^2-2*c*t) (hp : 0<1+t^2+2*c*t) :
    cubicRayMajorant c t=
      3*(1+t^2-2*c*t)^(-(2/3:ℝ))*(1+t^2+2*c*t)^(-(1/3:ℝ))+
        1/(1+t^2+2*c*t) := by
  have hD : 0<1+t^2 := by positivity
  have hminus : 1-2*c*t/(1+t^2)=(1+t^2-2*c*t)/(1+t^2) := by field_simp
  have hplus : 1+2*c*t/(1+t^2)=(1+t^2+2*c*t)/(1+t^2) := by field_simp
  have hprod : ((1+t^2-2*c*t)/(1+t^2))^2*((1+t^2+2*c*t)/(1+t^2))=
      ((1+t^2-2*c*t)^2*(1+t^2+2*c*t))/(1+t^2)^3 := by field_simp
  unfold cubicRayMajorant cubicComparisonIntegrand
  rw [hminus,hplus,hprod,Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (sq_nonneg _) hp.le,
    ←Real.rpow_natCast_mul hm.le,←Real.rpow_natCast_mul hD.le]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)*(-(1/3:ℝ))= -1 by norm_num,
    show (2:ℝ)*(-(1/3:ℝ))= -(2/3:ℝ) by norm_num,Real.rpow_neg_one]
  field_simp

theorem cubicRayMajorant_reciprocal (c t : ℝ) (ht : 0<t) :
    t⁻¹^2*cubicRayMajorant c t⁻¹=cubicRayMajorant c t := by
  have hD : 0<1+t^2 := by positivity
  have hDi : 0<1+t⁻¹^2 := by positivity
  have harg : 2*c*t⁻¹/(1+t⁻¹^2)=2*c*t/(1+t^2) := by field_simp; ring
  unfold cubicRayMajorant
  rw [harg]
  field_simp; ring

theorem cubic_ray_quadratics_pos (c t : ℝ) (hc : 0≤c) (hc1 : c<1) :
    0<1+t^2-2*c*t ∧ 0<1+t^2+2*c*t := by
  constructor
  · by_cases ht : 0≤t
    · by_cases hz : t=0
      · simp [hz]
      · nlinarith [sq_nonneg (t-1),mul_pos (sub_pos.mpr hc1) (lt_of_le_of_ne ht (Ne.symm hz))]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge ht),sq_nonneg t]
  · by_cases ht : 0≤t
    · nlinarith [mul_nonneg hc ht,sq_nonneg t]
    · nlinarith [sq_nonneg (t+1),mul_neg_of_pos_of_neg (sub_pos.mpr hc1) (lt_of_not_ge ht)]

theorem continuous_cubicRayMajorant (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    Continuous (cubicRayMajorant c) := by
  have he : cubicRayMajorant c=fun t : ℝ =>
      3*(1+t^2-2*c*t)^(-(2/3:ℝ))*(1+t^2+2*c*t)^(-(1/3:ℝ))+
        1/(1+t^2+2*c*t) := by
    funext t
    exact cubicRayMajorant_expansion c t (cubic_ray_quadratics_pos c t hc hc1).1
      (cubic_ray_quadratics_pos c t hc hc1).2
  rw [he]
  apply Continuous.add
  · apply Continuous.mul
    · exact ((by fun_prop : Continuous (fun t : ℝ => 1+t^2-2*c*t)).rpow_const
        (fun t => Or.inl (cubic_ray_quadratics_pos c t hc hc1).1.ne')).const_mul 3
    · exact (by fun_prop : Continuous (fun t : ℝ => 1+t^2+2*c*t)).rpow_const
        (fun t => Or.inl (cubic_ray_quadratics_pos c t hc hc1).2.ne')
  · exact continuous_const.div (by fun_prop)
      (fun t => (cubic_ray_quadratics_pos c t hc hc1).2.ne')

theorem cubicRayMajorant_nonneg (c t : ℝ) (hc : 0≤c) (hc1 : c<1) :
    0≤cubicRayMajorant c t := by
  rw [cubicRayMajorant_expansion c t (cubic_ray_quadratics_pos c t hc hc1).1
      (cubic_ray_quadratics_pos c t hc hc1).2]
  have hp := (cubic_ray_quadratics_pos c t hc hc1).2
  have hm := (cubic_ray_quadratics_pos c t hc hc1).1
  positivity

theorem cubic_sin_two_arctan (t : ℝ) :
    Real.sin (2*Real.arctan t)=2*t/(1+t^2) := by
  rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  have hD : 0<1+t^2 := by positivity
  have hs := Real.sq_sqrt hD.le
  field_simp
  linear_combination -t*hs

theorem cubic_ray_interval_integral (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    2*(∫ t in (0:ℝ)..1, cubicRayMajorant c t)=
      ∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (c*Real.cos t) := by
  have hsin : Continuous (fun t : ℝ => cubicComparisonIntegrand (c*Real.sin t)) := by
    have heq : (fun t : ℝ => cubicComparisonIntegrand (c*Real.sin t))=
        (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t)) ∘ (fun t : ℝ => Real.pi/2-t) := by
      funext t
      dsimp only [Function.comp_def]
      rw [Real.cos_pi_div_two_sub]
    rw [heq]
    exact (continuous_cubic_comparison_integrand_cos c hc hc1).comp
      (continuous_const.sub continuous_id)
  have he := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=1) (f:=fun t : ℝ => 2*Real.arctan t)
    (f':=fun t : ℝ => 2/(1+t^2))
    (g:=fun t : ℝ => cubicComparisonIntegrand (c*Real.sin t))
    (fun t _ => by convert (Real.hasDerivAt_arctan t).const_mul 2 using 1; ring)
    ((continuous_const.div (by fun_prop) (fun t => by positivity)).continuousOn) hsin
  simp only [Function.comp_def,cubic_sin_two_arctan,Real.arctan_zero,mul_zero,
    Real.arctan_one,show (2:ℝ)*(Real.pi/4)=Real.pi/2 by ring] at he
  have hr := intervalIntegral.integral_comp_sub_left
    (a:=(0:ℝ)) (b:=Real.pi/2)
    (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t)) (Real.pi/2)
  simp only [sub_self,sub_zero,Real.cos_pi_div_two_sub] at hr
  rw [←hr,←he,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  unfold cubicRayMajorant
  rw [show c*(2*t/(1+t^2))=2*c*t/(1+t^2) by ring]
  ring

theorem cubic_ray_lintegral (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (cubicRayMajorant c t))=
      ENNReal.ofReal (∫ t in (0:ℝ)..(Real.pi/2),
        cubicComparisonIntegrand (c*Real.cos t)) := by
  rw [lintegral_positive_reciprocal_symmetry _ (by
    intro t ht
    rw [←ENNReal.ofReal_mul (by positivity),cubicRayMajorant_reciprocal c t ht.1])]
  have hi : IntegrableOn (cubicRayMajorant c) (Ioo 0 1) :=
    (continuous_cubicRayMajorant c hc hc1).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun t => cubicRayMajorant_nonneg c t hc hc1))]
  rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=1)),
    ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    cubic_ray_interval_integral c hc hc1]

end EHP
