module

public import EHP.BetaGapGamma
public import EHP.BetaGapKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace EHP

theorem betaGapValue_regularized (s : ℝ) (hs : -1<s) (hs₀ : s≠0) :
    betaGapValue s = (2:ℝ)^s * (2/s + 2*betaGapIntegral (s/2)) := by
  rw [betaGapValue_eq_beta s hs hs₀, beta_half_square_integral]
  have h := betaGap_integral_identity (s/2) (by linarith)
  rw [show 2*(s/2)=s by ring] at h
  calc
    _ = (2:ℝ)^s * (2/s * ((s+1)*(∫ u in (0:ℝ)..1, (1-u^2)^(s/2)))) := by ring
    _ = _ := by rw [h]; field_simp

theorem betaGapIntegral_zero : betaGapIntegral 0 = Real.log 2 := by
  calc
    _ = ∫ u in (0:ℝ)..1, (1+u)⁻¹ := by simp only [betaGapIntegral, Real.rpow_zero, one_div]
    _ = ∫ t in (1:ℝ)..2, t⁻¹ := by
      simpa only [add_zero, one_add_one_eq_two] using
        intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1) (fun t : ℝ => t⁻¹) 1
    _ = _ := by rw [integral_inv_of_pos (by norm_num) (by norm_num), div_one]

theorem betaGapIntegral_pair_lower (x : ℝ) (hx : 0<x) (hx₁ : x<1) :
    2*Real.log 2 ≤ (2:ℝ)^x*betaGapIntegral (x/2) + (2:ℝ)^(-x)*betaGapIntegral (-x/2) := by
  rw [← betaGapIntegral_zero]
  unfold betaGapIntegral
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have h₁ := (betaGap_quotient_integrable (x/2) (by linarith)).const_mul ((2:ℝ)^x)
  have h₂ := (betaGap_quotient_integrable (-x/2) (by linarith)).const_mul ((2:ℝ)^(-x))
  rw [← intervalIntegral.integral_add h₁ h₂]
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((betaGap_quotient_integrable 0 (by norm_num)).const_mul 2) (h₁.add h₂)
  intro u hu
  have hden : 0 < 1+u := by linarith [hu.1]
  have hu₂ : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) hden]
  let A : ℝ := (2:ℝ)^x*(1-u^2)^(x/2)
  have hA : 0<A := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hu₂ _)
  have hrec : (2:ℝ)^(-x)*(1-u^2)^(-x/2) = A⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_neg hu₂.le]
    simp [A, mul_comm]
  have ham : (2:ℝ) ≤ A + A⁻¹ := by
    calc
      _ ≤ (A^2+1)/A := (le_div_iff₀ hA).mpr (by nlinarith [sq_nonneg (A-1)])
      _ = _ := by field_simp
  simp only [Real.rpow_zero, ← mul_div_assoc, mul_one, ← add_div, hrec]
  exact div_le_div_of_nonneg_right ham hden.le

/-- The strict scalar inequality in the universal length bound. -/
theorem betaGapValue_pair_gt (x : ℝ) (hx : 0<x) (hx₁ : x<1) :
    8*Real.log 2 < betaGapValue x + betaGapValue (-x) := by
  have H := Real.self_lt_sinh_iff.mpr (mul_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) hx)
  rw [Real.sinh_eq] at H
  have hm : 4*Real.log 2 < 2/x*((2:ℝ)^x - (2:ℝ)^(-x)) := by
    rw [div_mul_eq_mul_div, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), mul_neg]
    apply (lt_div_iff₀ hx).mpr
    linarith only [H]
  have hk := betaGapIntegral_pair_lower x hx hx₁
  calc
    _ < 2/x*((2:ℝ)^x-(2:ℝ)^(-x)) +
        2*((2:ℝ)^x*betaGapIntegral (x/2) + (2:ℝ)^(-x)*betaGapIntegral (-x/2)) := by
      linarith only [hm,hk]
    _ = _ := by
      rw [betaGapValue_regularized x (by linarith) hx.ne',
        betaGapValue_regularized (-x) (by linarith) (neg_ne_zero.mpr hx.ne')]
      ring

end EHP
