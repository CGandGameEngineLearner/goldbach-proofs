module

public import EHP.CubicResolventGeometry
public import EHP.CubicRadialDensity

@[expose] public section

noncomputable section

open Polynomial Complex Real Set
open scoped ENNReal

namespace EHP

/-- The full cubic inverse-speed bound on either half of the rational
circle parameter. The two choices of sign are encoded by `σ`. -/
theorem cubic_ray_inverse_speed_bound (ζ b q v : ℂ) (σ t : ℝ)
    (hζ : ζ≠0) (hq : q=b+2*ζ^3) (hprod : q*(b-2*ζ^3)=1)
    (hqn : ‖q‖=1) (hv : ‖v‖=1) (hvi : v.im≠0) (hvr : 0≤v.re)
    (hv2 : v^2=q*(σ:ℂ)) (ht : 0<t) :
    ENNReal.ofReal (2*t*(‖q^2-1‖/‖1-q*(σ*t^2:ℝ)‖^2))*
        inverseSpeed (cubicNormalPolynomial ζ b)
          (unitCircleRealParameter q (σ*t^2:ℝ))≤
      ENNReal.ofReal ((2*‖ζ‖/3)*cubicRayMajorant v.re t) := by
  let η := (t:ℂ)*v
  let A := ‖1-η‖
  let B := ‖1+η‖
  have hmp := nonreal_ray_resolvent_no_poles v hvi t ht
  have hA : 0<A := norm_pos_iff.mpr hmp.1
  have hB : 0<B := norm_pos_iff.mpr hmp.2
  have hv0 : v≠0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hη0 : η≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hv0
  have hη2 : η^2=q*(σ*t^2:ℝ) := by
    dsimp only [η]
    rw [mul_pow,hv2]
    push_cast
    ring
  have hD : ‖1-q*(σ*t^2:ℝ)‖=A*B := by
    rw [←hη2,show 1-η^2=(1-η)*(1+η) by ring,norm_mul]
  have hDe : ‖1-η^2‖=A*B := by rw [hη2,hD]
  obtain ⟨u,hu3⟩ := IsAlgClosed.exists_pow_nat_eq (cubicResolvent η)
    (by norm_num : 0<(3:ℕ))
  have hureg := cubicResolvent_cubic_regular η u hmp.1 hmp.2 hη0 hu3
  have hρ3 : ‖u‖^3=B/A := by
    rw [←norm_pow,hu3,cubicResolvent,norm_div]
  have hρpos : 0<‖u‖ := norm_pos_iff.mpr hureg.1
  have hρ : 1≤‖u‖ := by
    have hge := cubicResolvent_norm_ge_one η (by
      dsimp only [η]
      simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
      exact mul_nonneg ht.le hvr) hmp.1
    rw [←hu3,norm_pow] at hge
    by_contra hn
    exact (pow_lt_one₀ (norm_nonneg u) (lt_of_not_ge hn) (by norm_num : (3:ℕ)≠0)).not_ge hge
  have htarget : b+ζ^3*(u^3+u⁻¹^3)=unitCircleRealParameter q (σ*t^2:ℝ) := by
    rw [inv_pow,hu3]
    exact cubicResolvent_target_identity ζ b q η _ hq hprod hmp.1 hmp.2 hη2
  have hdiff : ‖u^3-u⁻¹^3‖=4*t/(A*B) := by
    rw [inv_pow,hu3,cubicResolvent_difference η hmp.1 hmp.2,norm_div,norm_mul,
      Complex.norm_ofNat,hDe]
    dsimp only [η]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,hv,mul_one]
  have hspeed := cubic_inverse_speed_bound ζ b u hζ hρ hureg.2
  rw [htarget,hdiff] at hspeed
  have hpos : 0<‖ζ‖ := norm_pos_iff.mpr hζ
  have hA2 : A^2=1+t^2-2*v.re*t := by
    convert (cubicResolvent_ray_norm_sq v hv t).2 using 1; ring
  have hB2 : B^2=1+t^2+2*v.re*t := by
    convert (cubicResolvent_ray_norm_sq v hv t).1 using 1; ring
  have hmajor : (3*‖u‖+‖u‖⁻¹^3)/(A*B)=cubicRayMajorant v.re t := by
    rw [cubic_radial_density_identity A B ‖u‖ hA hB hρpos hρ3,hA2,hB2,
      cubicRayMajorant_expansion v.re t
        (by rw [←hA2]; positivity) (by rw [←hB2]; positivity)]
  calc
    _≤ENNReal.ofReal (2*t*(‖q^2-1‖/‖1-q*(σ*t^2:ℝ)‖^2))*
        ENNReal.ofReal ((3*‖u‖+‖u‖⁻¹^3)/(3*‖ζ‖^2*(4*t/(A*B)))) :=
      mul_le_mul' le_rfl hspeed
    _=ENNReal.ofReal ((2*‖ζ‖/3)*((3*‖u‖+‖u‖⁻¹^3)/(A*B))) := by
      rw [←ENNReal.ofReal_mul (by positivity),hD,cubic_circle_parameter_numerator ζ b q hq hprod hqn]
      congr 1
      field_simp
    _=_ := by rw [hmajor]

end EHP
