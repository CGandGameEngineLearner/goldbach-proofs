module

public import EHP.CubicIntegralMajorant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace EHP

theorem cubic_cos_two_arctan (t : ℝ) :
    Real.cos (2*Real.arctan t)=(1-t^2)/(1+t^2) := by
  rw [Real.cos_two_mul,Real.cos_sq_arctan]
  field_simp
  ring

theorem cubic_comparison_integral_half_angle (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (c*Real.cos t))=
      ∫ t in (0:ℝ)..1,
        cubicComparisonIntegrand (c*((1-t^2)/(1+t^2)))*(2/(1+t^2)) := by
  have he := intervalIntegral.integral_comp_mul_deriv
    (a:=(0:ℝ)) (b:=1) (f:=fun t : ℝ => 2*Real.arctan t)
    (f':=fun t : ℝ => 2/(1+t^2))
    (g:=fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t))
    (fun t _ => by convert (Real.hasDerivAt_arctan t).const_mul 2 using 1; ring)
    ((continuous_const.div (by fun_prop) (fun t => by positivity)).continuousOn)
    (continuous_cubic_comparison_integrand_cos c hc hc1)
  simp only [Function.comp_def,cubic_cos_two_arctan,Real.arctan_zero,mul_zero,
    Real.arctan_one,show (2:ℝ)*(Real.pi/4)=Real.pi/2 by ring] at he
  exact he.symm

theorem cubic_half_angle_integrand (τ t : ℝ) (hτ : 0<τ) :
    cubicComparisonIntegrand (((1-τ^2)/(1+τ^2))*((1-t^2)/(1+t^2)))*
        (2/(1+t^2))=
      (1+τ^2)*(3*(τ^2+t^2)^(-(2/3:ℝ))*(1+τ^2*t^2)^(-(1/3:ℝ))+
        1/(1+τ^2*t^2)) := by
  have hL : 0<1+τ^2 := by positivity
  have hT : 0<1+t^2 := by positivity
  have hA : 0<τ^2+t^2 := by nlinarith [sq_pos_of_pos hτ,sq_nonneg t]
  have hB : 0<1+τ^2*t^2 := by positivity
  have hm : 1-((1-τ^2)/(1+τ^2))*((1-t^2)/(1+t^2))=
      2*(τ^2+t^2)/((1+τ^2)*(1+t^2)) := by field_simp; ring
  have hp : 1+((1-τ^2)/(1+τ^2))*((1-t^2)/(1+t^2))=
      2*(1+τ^2*t^2)/((1+τ^2)*(1+t^2)) := by field_simp; ring
  have hD : (2*(τ^2+t^2)/((1+τ^2)*(1+t^2)))^2*
      (2*(1+τ^2*t^2)/((1+τ^2)*(1+t^2)))=
      (2/((1+τ^2)*(1+t^2)))^3*(τ^2+t^2)^2*(1+τ^2*t^2) := by ring
  unfold cubicComparisonIntegrand
  rw [hm,hp,hD,Real.mul_rpow (by positivity) hB.le,
    Real.mul_rpow (by positivity) (sq_nonneg _),
    ←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast_mul hA.le]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)*(-(1/3:ℝ))= -1 by norm_num,
    show (2:ℝ)*(-(1/3:ℝ))= -(2/3:ℝ) by norm_num,Real.rpow_neg_one]
  field_simp

end EHP
