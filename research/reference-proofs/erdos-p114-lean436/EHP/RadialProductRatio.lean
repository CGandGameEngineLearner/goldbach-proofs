module

public import EHP.CenteredDiskFactors

@[expose] public section
noncomputable section
open Complex Finset

namespace EHP

private theorem norm_one_sub_real_mul_sq (a : ℝ) (z : ℂ) :
    ‖1-(a:ℂ)*z‖^2 = 1-2*a*z.re+a^2*‖z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- An affine majorant in the real part. Its slope disappears after
averaging the factors of a centered polynomial. -/
private theorem radial_ratio_square (z : ℂ) (hz : ‖z‖≤1) (d : ℝ) (hd : 0≤d) (hd' : d<1) :
    (‖1-z‖/‖1-(d:ℂ)*z‖)^2 ≤ 2/(1+d^2)-2*(1-d)^2/(1+d^2)^2*z.re := by
  let x := z.re
  let q := ‖z‖^2
  have hx : x≤1 := (Complex.re_le_norm z).trans hz
  have hq : q≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hdz : ‖(d:ℂ)*z‖≤d := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hd
  have hden : 0<1-2*d*x+d^2*q := by
    rw [show 1-2*d*x+d^2*q=‖1-(d:ℂ)*z‖^2 from (norm_one_sub_real_mul_sq d z).symm]
    exact sq_pos_of_pos (norm_pos_iff.mpr (inverse_disk_nonzero _ d hd' hdz))
  have hpos : 0<1-2*d*x+d^2 := by
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hd'), mul_nonneg hd (sub_nonneg.mpr hx)]
  have hD : 0<1+d^2 := by positivity
  have hz' : ‖1-z‖^2=1-2*x+q := by
    simpa only [Complex.ofReal_one,one_mul,mul_one,one_pow] using norm_one_sub_real_mul_sq 1 z
  rw [div_pow,hz',norm_one_sub_real_mul_sq]
  change (1-2*x+q)/(1-2*d*x+d^2*q)≤_
  calc
    _ ≤ (2-2*x)/(1-2*d*x+d^2) := by
      apply (div_le_div_iff₀ hden hpos).mpr
      have hlast : 0≤1+d-2*d*x := by
        linarith only [hd',mul_nonneg hd (sub_nonneg.mpr hx)]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hd'.le)) hlast]
    _ ≤ _ := by
      change _ ≤ 2/(1+d^2)-2*(1-d)^2/(1+d^2)^2*x
      apply (div_le_iff₀ hpos).mpr
      field_simp [hD.ne']
      nlinarith only [mul_nonneg (mul_nonneg hd (sq_nonneg (1-d))) (sq_nonneg x)]

/-- For two points on the same radius the ratio of root products has a
uniform upper bound, including when the outer point tends to the circle. -/
theorem centered_radial_product_ratio {m : ℕ} (hm : 0<m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (hξ : ∀ i, ‖ξ i‖≤1) (u : ℂ) (hu : ‖u‖≤1)
    (d W : ℝ) (hd : 0≤d) (hd' : d<1) (hW : 0≤W) (hW₂ : 2≤W^2) :
    ‖rootProduct ξ u‖/‖rootProduct ξ ((d:ℂ)*u)‖ ≤ W^m := by
  let z := fun i => ξ i*u
  have hzu (i : Fin m) : ‖z i‖≤1 := by
    simpa only [z,norm_mul,one_mul] using mul_le_mul (hξ i) hu (norm_nonneg _) zero_le_one
  let v := fun i => ‖1-z i‖/‖1-(d:ℂ)*z i‖
  have hv (i : Fin m) : 0≤v i := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc' : ∑ i, (z i).re = 0 := by simp only [z,←Complex.re_sum,←sum_mul,hc,zero_mul,Complex.zero_re]
  have hs := sum_le_sum (s:=univ) (fun i _ => radial_ratio_square (z i) (hzu i) d hd hd')
  simp only [sum_sub_distrib,←mul_sum,hc',mul_zero,sub_zero,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hs
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hmean : (∑ i, (v i)^2)/(m:ℝ)≤W^2 := by
    apply (div_le_iff₀ hm').mpr
    have h : 2/(1+d^2)≤(2:ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [sq_nonneg d]
    simpa only [mul_comm (W^2) (m:ℝ)] using hs.trans
      (mul_le_mul_of_nonneg_left (h.trans hW₂) hm'.le)
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin m => (1:ℝ)) (fun i => (v i)^2)
    (fun _ _ => zero_le_one) (by simpa using hm') (fun i _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _)
    (h.trans hmean) m
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hm.ne'] at hp
  have hprod : (∏ i, v i) ≤ W^m := by
    apply (sq_le_sq₀ (prod_nonneg (fun i _ => hv i)) (pow_nonneg hW _)).mp
    simpa only [Finset.prod_pow,←pow_mul,mul_comm m 2] using hp
  simpa only [v,z,rootProduct,norm_prod,prod_div_distrib,mul_left_comm (d:ℂ)] using hprod

end EHP
