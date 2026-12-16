module

public import EHP.ArctanIntegralSubstitution
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem affine_cos_pos (a b θ : ℝ) (hab : |b| < a) : 0 < a-b*Real.cos θ := by
  have h : b*Real.cos θ ≤ |b| := calc
    _ ≤ |b*Real.cos θ| := le_abs_self _
    _ = |b| * |Real.cos θ| := abs_mul _ _
    _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
    _ = _ := mul_one _
  linarith

theorem lintegral_inv_affine_cos (a b : ℝ) (hab : |b| < a) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (1/(a-b*Real.cos θ))) =
      ENNReal.ofReal (Real.pi/Real.sqrt (a^2-b^2)) := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hm : 0 < a-b := by linarith [le_abs_self b]
  have hp : 0 < a+b := by linarith [neg_abs_le b]
  rw [lintegral_arctan_double]
  have hc (x : ℝ) : Real.cos (2*Real.arctan x) = (1-x^2)/(1+x^2) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp
    ring
  have he (x : ℝ) : (2/(1+x^2))*(1/(a-b*Real.cos (2*Real.arctan x))) =
      2*(1/((a-b)+(a+b)*x^2)) := by
    rw [hc]
    have hD : (a-b)+(a+b)*x^2 ≠ 0 := by positivity
    have hq : a-b*((1-x^2)/(1+x^2)) = ((a-b)+(a+b)*x^2)/(1+x^2) := by
      field_simp
      ring
    rw [hq, one_div_div]
    field_simp [hD]
  have hpoint (x : ℝ) : ENNReal.ofReal (2/(1+x^2))*
      ENNReal.ofReal (1/(a-b*Real.cos (2*Real.arctan x))) =
      ENNReal.ofReal 2 * ENNReal.ofReal (1/((a-b)+(a+b)*x^2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), he, ENNReal.ofReal_mul (by norm_num)]
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_inv_positive_quadratic _ _ hm hp,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (a-b)*(a+b)=a^2-b^2 by ring]
  congr 1
  ring

theorem integral_inv_affine_cos (a b : ℝ) (hab : |b| < a) :
    (∫ θ in (0 : ℝ)..Real.pi, 1/(a-b*Real.cos θ)) =
      Real.pi/Real.sqrt (a^2-b^2) := by
  have hc : Continuous (fun θ : ℝ => 1/(a-b*Real.cos θ)) :=
    continuous_const.div (by fun_prop) (fun θ => (affine_cos_pos a b θ hab).ne')
  have hi := hc.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := Real.pi) (μ := volume)
  have h := lintegral_inv_affine_cos a b hab
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
      (fun θ => (one_div_pos.mpr (affine_cos_pos a b θ hab)).le))] at h
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun θ =>
    (one_div_pos.mpr (affine_cos_pos a b θ hab)).le)),
    ENNReal.toReal_ofReal (by positivity), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le] at ht
  exact ht

theorem integral_sin_sq_div_affine_cos (a b : ℝ) (hab : |b| < a) :
    (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ)^2/(a-b*Real.cos θ)) =
      Real.pi/(a+Real.sqrt (a^2-b^2)) := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [intervalIntegral.integral_div, integral_sin_sq, Real.sqrt_sq ha.le]
    simp
    ring
  let d : ℝ := Real.sqrt (a^2-b^2)
  have hd2 : d^2 = a^2-b^2 := Real.sq_sqrt (by nlinarith [sq_abs b, abs_nonneg b])
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith [sq_abs b, abs_nonneg b])
  have hden := affine_cos_pos a b
  have hc : Continuous (fun θ : ℝ => 1/(a-b*Real.cos θ)) :=
    continuous_const.div (by fun_prop) (fun θ => (hden θ hab).ne')
  have hi := hc.intervalIntegrable (μ := volume) (0 : ℝ) Real.pi
  have hpt (θ : ℝ) : b^2*((Real.sin θ)^2/(a-b*Real.cos θ)) =
      (a+b*Real.cos θ) - d^2*(1/(a-b*Real.cos θ)) := by
    rw [hd2]
    field_simp [(hden θ hab).ne']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hInt : b^2*(∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ)^2/(a-b*Real.cos θ)) =
      Real.pi*(a-d) := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (hi.const_mul _), intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_cos, integral_inv_affine_cos a b hab]
    change (Real.pi-0)*a+b*(Real.sin Real.pi-Real.sin 0)-d^2*(Real.pi/d) = _
    simp only [Real.sin_pi, Real.sin_zero, sub_zero, mul_zero, add_zero]
    field_simp
  have had : a-d ≠ 0 := by
    intro he
    have : a = d := sub_eq_zero.mp he
    rw [this] at hd2
    have : b^2 = 0 := by linarith
    exact hb (sq_eq_zero_iff.mp this)
  apply (eq_div_iff (ne_of_gt (add_pos ha hd))).mpr
  apply mul_left_cancel₀ had
  calc
    _ = b^2*(∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ)^2/(a-b*Real.cos θ)) := by
      have he : (a-d)*(a+d) = b^2 := by nlinarith
      rw [mul_comm (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ)^2/(a-b*Real.cos θ)), ← mul_assoc, he]
    _ = _ := by rw [hInt]; ring

end EHP
