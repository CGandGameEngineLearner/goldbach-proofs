module

public import EHP.CubicNearIntegral

@[expose] public section

noncomputable section

open Real MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- The scalar part of the strict cubic comparison. The positive scale
is specified by its cube, so no choice of a complex cube root enters. -/
theorem cubic_two_integrals_strict (τ s : ℝ) (hτ : 0<τ) (hτ1 : τ<1)
    (hs : 0≤s) (hs3 : s^3=2*τ*(1-τ^2)/(1+τ^2)^2)
    (hb : 2*τ/(1+τ^2)≤5/7) :
    (2*s/3)*
      ((∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*Real.cos t))+
       (∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand ((2*τ/(1+τ^2))*Real.cos t)))<
      (length (model 3)).toReal := by
  let I := ∫ t in Ioi (0:ℝ), (1+t^2)^(-(2/3:ℝ))
  have hI : 0≤I := integral_nonneg (fun _ => by positivity)
  have hL : 0<1+τ^2 := by positivity
  have hm : 0<1-τ^2 := by nlinarith
  have hspos : 0<s := by
    have hp : 0<s^3 := hs3 ▸ div_pos (mul_pos (by positivity) hm) (sq_pos_of_pos hL)
    exact lt_of_le_of_ne hs (by intro he; simpa [←he] using hp.ne')
  have hnear := cubic_comparison_near_one_bound τ hτ hτ1.le
  have hsmall := cubic_comparison_integral_lt_eight (2*τ/(1+τ^2)) (by positivity) hb
  have hcancel1 : τ^(-(1/3:ℝ))*τ^(1/3:ℝ)=1 := by
    rw [←Real.rpow_add hτ]
    norm_num
  have hcancel7 : τ^(-(1/3:ℝ))*τ^(7/3:ℝ)=τ^2 := by
    rw [←Real.rpow_add hτ]
    norm_num
  have hrewrite :
      3*(1+τ^2)*τ^(-(1/3:ℝ))*(I-3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ))+
        (1+τ^2)+8=
      3*(1+τ^2)*τ^(-(1/3:ℝ))*I-(50/7)*τ^2+(6/7)*τ^4 := by
    linear_combination -9*(1+τ^2)*hcancel1+(6/7)*(1+τ^2)*hcancel7
  have hneg : -(50/7)*τ^2+(6/7)*τ^4<0 := by
    have hsqr : τ^2<1 := by nlinarith
    nlinarith [sq_pos_of_pos hτ,mul_lt_mul_of_pos_left hsqr (sq_pos_of_pos hτ)]
  have hsum :
      (∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*Real.cos t))+
       (∫ t in (0:ℝ)..(Real.pi/2),
          cubicComparisonIntegrand ((2*τ/(1+τ^2))*Real.cos t))<
      3*(1+τ^2)*τ^(-(1/3:ℝ))*I := by
    change _≤3*(1+τ^2)*τ^(-(1/3:ℝ))*(I-3*τ^(1/3:ℝ)+(2/7)*τ^(7/3:ℝ))+(1+τ^2) at hnear
    linarith
  have hcube : (τ^(-(1/3:ℝ)))^3=τ⁻¹ := by
    rw [←Real.rpow_mul_natCast hτ.le]
    norm_num [Real.rpow_neg_one]
  have hAPow : (2*s*(1+τ^2)*τ^(-(1/3:ℝ)))^3=16*(1-τ^4) := by
    simp only [mul_pow,hs3,hcube]
    field_simp
    ring
  have hBPow : ((2:ℝ)^(4/3:ℝ))^3=16 := by
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hAB : 2*s*(1+τ^2)*τ^(-(1/3:ℝ))≤(2:ℝ)^(4/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by norm_num : (3:ℕ)≠0)).mp
    rw [hAPow,hBPow]
    nlinarith [pow_nonneg hτ.le 4]
  rw [cubic_model_length_positive_integral,ENNReal.toReal_ofReal (by positivity)]
  change _<(2:ℝ)^(4/3:ℝ)*I
  calc
    _<(2*s/3)*(3*(1+τ^2)*τ^(-(1/3:ℝ))*I) :=
      mul_lt_mul_of_pos_left hsum (by positivity)
    _=(2*s*(1+τ^2)*τ^(-(1/3:ℝ)))*I := by ring
    _≤(2:ℝ)^(4/3:ℝ)*I := mul_le_mul_of_nonneg_right hAB hI

end EHP
