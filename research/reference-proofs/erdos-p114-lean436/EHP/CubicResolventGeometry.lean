module

public import EHP.CubicInverseSpeedBound
public import EHP.UnitCircleRealParameter

@[expose] public section

noncomputable section

open Polynomial Complex Set
open scoped ENNReal NNReal

namespace EHP

def cubicResolvent (η : ℂ) : ℂ := (1+η)/(1-η)

theorem cubicResolvent_nonzero (η : ℂ) (hm : 1-η≠0) (hp : 1+η≠0) :
    cubicResolvent η≠0 := div_ne_zero hp hm

theorem cubicResolvent_sum (η : ℂ) (hm : 1-η≠0) (hp : 1+η≠0) :
    cubicResolvent η+(cubicResolvent η)⁻¹=2*(1+η^2)/(1-η^2) := by
  have hd : 1-η^2≠0 := by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp
  unfold cubicResolvent
  field_simp
  ring

theorem cubicResolvent_difference (η : ℂ) (hm : 1-η≠0) (hp : 1+η≠0) :
    cubicResolvent η-(cubicResolvent η)⁻¹=4*η/(1-η^2) := by
  have hd : 1-η^2≠0 := by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp
  unfold cubicResolvent
  field_simp
  ring

theorem cubicResolvent_norm_ge_one (η : ℂ) (hη : 0≤η.re) (hm : 1-η≠0) :
    1≤‖cubicResolvent η‖ := by
  rw [cubicResolvent,norm_div,le_div_iff₀ (norm_pos_iff.mpr hm),one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,add_re,add_im,
    one_re,one_im,zero_add,zero_sub]
  nlinarith

theorem cubicResolvent_cubic_regular (η u : ℂ) (hm : 1-η≠0) (hp : 1+η≠0)
    (hη : η≠0) (hu3 : u^3=cubicResolvent η) : u≠0 ∧ u^6≠1 := by
  have hU := cubicResolvent_nonzero η hm hp
  have hu : u≠0 := by intro h; simp [h] at hu3; exact hU hu3.symm
  refine ⟨hu,?_⟩
  intro he
  have hUsq : (cubicResolvent η)^2=1 := by rw [←hu3]; convert he using 1; ring
  have hUinv : (cubicResolvent η)⁻¹=cubicResolvent η := by
    apply mul_left_cancel₀ hU
    rw [mul_inv_cancel₀ hU,←pow_two,hUsq]
  have hd := cubicResolvent_difference η hm hp
  rw [hUinv,sub_self] at hd
  have hzero := (div_eq_zero_iff.mp hd.symm).resolve_right (by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp)
  exact hη ((mul_eq_zero.mp hzero).resolve_left (by norm_num))

/-- This identity connects the cubic resolvent to a complete rational
parameter of the unit circle. -/
theorem cubicResolvent_target_identity (ζ b q η x : ℂ)
    (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hm : 1-η≠0) (hp : 1+η≠0) (hη : η^2=q*x) :
    b+ζ^3*(cubicResolvent η+(cubicResolvent η)⁻¹)=unitCircleRealParameter q x := by
  have hd : 1-η^2≠0 := by
    rw [show 1-η^2=(1-η)*(1+η) by ring]
    exact mul_ne_zero hm hp
  have hdx : 1-q*x≠0 := by rwa [hη] at hd
  rw [cubicResolvent_sum η hm hp,hη,unitCircleRealParameter]
  field_simp
  linear_combination -x*hprod-hq

theorem cubic_circle_parameter_numerator (ζ b q : ℂ)
    (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1) (hqn : ‖q‖=1) :
    ‖q^2-1‖=4*‖ζ‖^3 := by
  have he : q^2-1=4*q*ζ^3 := by
    linear_combination q*hq+hprod
  rw [he,norm_mul,norm_mul,norm_pow,norm_ofNat,hqn,mul_one]

theorem nonreal_ray_resolvent_no_poles (v : ℂ) (hvi : v.im≠0) (t : ℝ) (ht : 0<t) :
    1-(t:ℂ)*v≠0 ∧ 1+(t:ℂ)*v≠0 := by
  have him : ((t:ℂ)*v).im≠0 := by
    simpa only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] using mul_ne_zero ht.ne' hvi
  constructor
  · intro h
    have hh := congrArg Complex.im h
    simp only [sub_im,one_im,zero_im] at hh
    apply him
    linarith
  · intro h
    have hh := congrArg Complex.im h
    simp only [add_im,one_im,zero_im,zero_add] at hh
    exact him hh

theorem cubicResolvent_ray_norm_sq (v : ℂ) (hv : ‖v‖=1) (t : ℝ) :
    ‖1+(t:ℂ)*v‖^2=1+t^2+2*t*v.re ∧
    ‖1-(t:ℂ)*v‖^2=1+t^2-2*t*v.re := by
  have hv2 := unit_norm_coordinates v hv
  constructor <;>
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,
      mul_re,mul_im,one_re,one_im,ofReal_re,ofReal_im,zero_mul,
      zero_add,add_zero,sub_zero] <;>
    linear_combination t^2*hv2

theorem cubicResolvent_ray_norm (v : ℂ) (hv : ‖v‖=1) (t : ℝ) :
    ‖cubicResolvent ((t:ℂ)*v)‖^2=(1+t^2+2*t*v.re)/(1+t^2-2*t*v.re) := by
  rw [cubicResolvent,norm_div,div_pow,
    (cubicResolvent_ray_norm_sq v hv t).1,(cubicResolvent_ray_norm_sq v hv t).2]

end EHP
