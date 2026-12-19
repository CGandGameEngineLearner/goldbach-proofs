module

public import EHP.CubicModelIntegral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace EHP

theorem cubic_kernel_bernoulli (s : ℝ) (hs : 0≤s) :
    1-(2/3)*s≤(1+s)^(-(2/3:ℝ)) := by
  have hp : 0<1+s := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (by linarith : -1≤s)
    (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)≤1)
  rw [Real.rpow_neg hp.le]
  have hq : 0<(1+s)^(2/3:ℝ) := Real.rpow_pos_of_pos hp _
  have ha : (1+(2/3)*s)⁻¹≤((1+s)^(2/3:ℝ))⁻¹ :=
    (inv_le_inv₀ (by positivity) hq).mpr hb
  have hsmall : 1-(2/3)*s≤(1+(2/3)*s)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg s]
  exact hsmall.trans ha

theorem cubic_kernel_tail_pointwise (t : ℝ) (ht : 0<t) :
    t^(-(4/3:ℝ))-(2/3)*t^(-(10/3:ℝ))≤(1+t^2)^(-(2/3:ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (cubic_kernel_bernoulli (t⁻¹^2) (by positivity))
    (Real.rpow_nonneg ht.le (-(4/3:ℝ)))
  have he : (1+t^2)^(-(2/3:ℝ))=
      t^(-(4/3:ℝ))*(1+t⁻¹^2)^(-(2/3:ℝ)) := by
    rw [show 1+t^2=t^2*(1+t⁻¹^2) by field_simp; ring,
      Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul ht.le]
    norm_num
  have hpow : t^(-(4/3:ℝ))*t⁻¹^2=t^(-(10/3:ℝ)) := by
    rw [←Real.rpow_neg_one,←Real.rpow_mul_natCast ht.le,←Real.rpow_add ht]
    norm_num
  rw [he]
  convert h using 1
  linear_combination (2/3)*hpow

theorem cubic_kernel_tail_lower_bound (R : ℝ) (hR : 0<R) :
    3*R^(-(1/3:ℝ))-(2/7)*R^(-(7/3:ℝ))≤
      ∫ t in Ioi R, (1+t^2)^(-(2/3:ℝ)) := by
  have h4 := integrableOn_Ioi_rpow_of_lt (by norm_num : -(4/3:ℝ)< -1) hR
  have h10 := integrableOn_Ioi_rpow_of_lt (by norm_num : -(10/3:ℝ)< -1) hR
  have hmono := setIntegral_mono_on (h4.sub (h10.const_mul (2/3)))
    cubic_model_kernel_integrable.integrableOn measurableSet_Ioi
    (fun t ht => cubic_kernel_tail_pointwise t (hR.trans ht))
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub h4 (h10.const_mul (2/3)),integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : -(4/3:ℝ)< -1) hR,
    integral_Ioi_rpow_of_lt (by norm_num : -(10/3:ℝ)< -1) hR] at hmono
  norm_num at hmono
  linarith

end EHP
