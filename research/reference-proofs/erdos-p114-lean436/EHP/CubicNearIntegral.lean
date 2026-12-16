module

public import EHP.CubicKernelTail
public import EHP.CubicHalfAngle

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace EHP

theorem cubic_shifted_kernel_scaling (τ : ℝ) (hτ : 0<τ) :
    (∫ t in (0:ℝ)..1, (τ^2+t^2)^(-(2/3:ℝ)))=
      τ^(-(1/3:ℝ))*(∫ t in (0:ℝ)..τ⁻¹, (1+t^2)^(-(2/3:ℝ))) := by
  have he (t : ℝ) : (τ^2+t^2)^(-(2/3:ℝ))=
      τ^(-(4/3:ℝ))*(1+(t/τ)^2)^(-(2/3:ℝ)) := by
    rw [show τ^2+t^2=τ^2*(1+(t/τ)^2) by field_simp,
      Real.mul_rpow (sq_nonneg _) (by positivity),←Real.rpow_natCast_mul hτ.le]
    norm_num
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t : ℝ => (1+t^2)^(-(2/3:ℝ))) hτ.ne']
  simp only [zero_div,one_div,smul_eq_mul]
  rw [←mul_assoc,show τ^(-(4/3:ℝ))*τ=τ^(-(1/3:ℝ)) by
    calc τ^(-(4/3:ℝ))*τ=τ^(-(4/3:ℝ))*τ^(1:ℝ) := by rw [Real.rpow_one]
         _=τ^(-(4/3:ℝ)+1) := (Real.rpow_add hτ _ _).symm
         _=_ := by norm_num]
  norm_num

theorem cubic_shifted_kernel_bound (τ : ℝ) (hτ : 0<τ) :
    (∫ t in (0:ℝ)..1, (τ^2+t^2)^(-(2/3:ℝ)))≤
      τ^(-(1/3:ℝ))*((∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ)))-
        3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ)) := by
  rw [cubic_shifted_kernel_scaling τ hτ]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
  have hi := intervalIntegral.integral_interval_add_Ioi
    (a:=(0:ℝ)) (b:=τ⁻¹) cubic_model_kernel_integrable.integrableOn
    cubic_model_kernel_integrable.integrableOn
  have ht := cubic_kernel_tail_lower_bound τ⁻¹ (inv_pos.mpr hτ)
  have hpow (a : ℝ) : (τ⁻¹)^(-a)=τ^a := by
    rw [Real.inv_rpow hτ.le,←Real.rpow_neg hτ.le,neg_neg]
  rw [hpow,hpow] at ht
  linarith

theorem cubic_comparison_near_one_bound (τ : ℝ) (hτ : 0<τ) (hτ1 : τ≤1) :
    (∫ t in (0:ℝ)..(Real.pi/2),
      cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*Real.cos t))≤
      3*(1+τ^2)*τ^(-(1/3:ℝ))*
        ((∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ)))-
          3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ))+(1+τ^2) := by
  have hL : 0<1+τ^2 := by positivity
  have hc : 0≤(1-τ^2)/(1+τ^2) := by
    apply div_nonneg _ hL.le
    nlinarith
  have hc1 : (1-τ^2)/(1+τ^2)<1 := by
    rw [div_lt_one hL]
    nlinarith [sq_pos_of_pos hτ]
  have hA (t : ℝ) : 0<τ^2+t^2 := by nlinarith [sq_pos_of_pos hτ,sq_nonneg t]
  have hB (t : ℝ) : 0<1+τ^2*t^2 := by positivity
  have hAc : Continuous (fun t : ℝ => (τ^2+t^2)^(-(2/3:ℝ))) :=
    (by fun_prop : Continuous (fun t : ℝ => τ^2+t^2)).rpow_const
      (fun t => Or.inl (hA t).ne')
  have hBc : Continuous (fun t : ℝ => (1+τ^2*t^2)^(-(1/3:ℝ))) :=
    (by fun_prop : Continuous (fun t : ℝ => 1+τ^2*t^2)).rpow_const
      (fun t => Or.inl (hB t).ne')
  have hBic : Continuous (fun t : ℝ => 1/(1+τ^2*t^2)) :=
    continuous_const.div (by fun_prop) (fun t => (hB t).ne')
  rw [cubic_comparison_integral_half_angle _ hc hc1]
  simp_rw [cubic_half_angle_integrand τ _ hτ]
  have hb : (∫ t in (0:ℝ)..1,
      (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))*(1+τ^2*t^2)^(-(1/3:ℝ))+
        1/(1+τ^2*t^2)))≤
      ∫ t in (0:ℝ)..1, (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))+1) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (((((hAc.const_mul 3).mul hBc).add hBic).const_mul _).intervalIntegrable _ _)
      ((((hAc.const_mul 3).add continuous_const).const_mul _).intervalIntegrable _ _)
    intro t _
    dsimp only [Pi.add_apply,Pi.mul_apply]
    have hbase : 1≤1+τ^2*t^2 := le_add_of_nonneg_right (by positivity)
    have hpower := Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num : -(1/3:ℝ)≤0)
    have hinv : 1/(1+τ^2*t^2)≤1 := (div_le_one (hB t)).mpr hbase
    apply mul_le_mul_of_nonneg_left _ hL.le
    have hpos : 0≤3*(τ^2+t^2)^(-(2/3:ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpower hpos]
  have hval : (∫ t in (0:ℝ)..1, (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))+1))=
      (1+τ^2)*(3*(∫ t in (0:ℝ)..1, (τ^2+t^2)^(-(2/3:ℝ)))+1) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hAc.const_mul 3).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    norm_num
  rw [hval] at hb
  have hbound := mul_le_mul_of_nonneg_left (cubic_shifted_kernel_bound τ hτ)
    (show 0≤3*(1+τ^2) by positivity)
  nlinarith

end EHP
