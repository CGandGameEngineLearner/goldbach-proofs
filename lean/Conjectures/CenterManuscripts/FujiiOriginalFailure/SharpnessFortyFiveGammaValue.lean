import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveGammaSwap
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveFirstIntegral
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveLogSwap

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Set MeasureTheory
namespace Fujii.SharpnessFortyFive

private lemma weight_test (y : ℝ) (s : ℂ) (x : ℝ) :
    weight s x * test y s = test (y + Real.log x) s := by
  simp only [weight, test, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [mul_comm (Real.log x : ℂ) s]
  ring

private lemma reflected_weight_test (y : ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    weight (1-s) x * test y s = (x : ℂ) * test (y - Real.log x) s := by
  have hw : weight (1-s) x = (x : ℂ) * Complex.exp (-(s * (Real.log x : ℂ))) := by
    rw [weight, show (Real.log x : ℂ) * (1-s) = (Real.log x : ℂ) + -(s * (Real.log x : ℂ)) by ring,
      Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx]
  rw [hw, test, test, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add]
  ring


lemma translated_inverse (d : ℝ) :
    lineValue (fun t ↦ test (Real.log X + d) (vertical (1/4) t)) =
      (Real.exp (-(4 * Real.exp (-d)^45)) : ℂ) := by
  rw [lineValue_vertical, test_inverse _ (by norm_num)]
  have he : Real.exp (-(Real.log X + d)) = Real.exp (-d) / X := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log X), Real.exp_log X_pos]
    ring
  rw [he, expKernel_at_scale]

lemma test_at_scale : lineValue (fun t ↦ test (Real.log X) (vertical (1/4) t)) = (Real.exp (-4) : ℂ) := by
  simpa only [add_zero, neg_zero, Real.exp_zero, one_pow, mul_one] using translated_inverse 0


private lemma kernel_height_value {x : ℝ} (hx : x ∈ Ioo 0 1) :
    lineValue (fun t ↦ kernelSum (vertical (1/4) t) x * test (Real.log X) (vertical (1/4) t)) =
      ((((x * Real.exp (-4) - Real.exp (-4*x^(-45:ℝ))) / (1-x^2) - secondary x : ℝ)) : ℂ) := by
  let y := Real.log X
  let A := fun t : ℝ ↦ (x : ℂ) * test y (vertical (1/4) t)
  let B := fun t : ℝ ↦ test (y + Real.log x) (vertical (1/4) t)
  let C := fun t : ℝ ↦ (x : ℂ) * test (y - Real.log x) (vertical (1/4) t)
  have hA : Integrable A := (test_integrable y (by norm_num : (0:ℝ) < 1/4)).const_mul _
  have hB : Integrable B := test_integrable _ (by norm_num)
  have hC : Integrable C := (test_integrable _ (by norm_num : (0:ℝ) < 1/4)).const_mul _
  have hform (t : ℝ) : kernelSum (vertical (1/4) t) x * test y (vertical (1/4) t) =
      (1-(x:ℂ)^2)⁻¹ * ((A t - B t) + (A t - C t)) := by
    dsimp only [kernelSum, digammaKernel, A, B, C]
    rw [← weight_test y (vertical (1/4) t) x, ← reflected_weight_test y (vertical (1/4) t) hx.1]
    simp only [div_eq_mul_inv]; ring
  have ha : lineValue A = (x : ℂ) * (Real.exp (-4) : ℂ) := by
    rw [show A = fun t ↦ (x : ℂ) * test (Real.log X) (vertical (1/4) t) from rfl,
      lineValue_const_mul, test_at_scale]
  have hpow : Real.exp (-Real.log x)^45 = x^(-45:ℝ) := by
    rw [Real.exp_neg, Real.exp_log hx.1, inv_pow, Real.rpow_neg hx.1.le,
      show (45:ℝ) = ((45:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hb : lineValue B = (Real.exp (-4*x^(-45:ℝ)) : ℂ) := by
    simpa only [B, y, hpow, neg_mul] using translated_inverse (Real.log x)
  have hc : lineValue C = (x : ℂ) * (Real.exp (-4*x^45) : ℂ) := by
    have hm := translated_inverse (-Real.log x)
    simp only [neg_neg, Real.exp_log hx.1] at hm
    dsimp only [C, y]
    rw [sub_eq_add_neg, lineValue_const_mul, hm, neg_mul]
  change lineValue (fun t ↦ kernelSum (vertical (1/4) t) x * test y (vertical (1/4) t)) = _
  simp_rw [hform]
  have hAB : Integrable (fun t ↦ A t - B t) := hA.sub hB
  have hAC : Integrable (fun t ↦ A t - C t) := hA.sub hC
  rw [lineValue_const_mul, lineValue_add hAB hAC, lineValue_sub hA hB,
    lineValue_sub hA hC, ha, hb, hc, secondary_eq]
  push_cast
  simp only [div_eq_mul_inv]; ring


theorem arch_at_scale :
    lineValue (fun t ↦ arch (vertical (1/4) t) * test (Real.log X) (vertical (1/4) t)) =
      ((firstIntegral + logIntegral : ℝ) : ℂ) := by
  rw [gamma_swap]
  have eqn : (∫ x in Ioo (0:ℝ) 1, lineValue (fun t ↦ kernelSum (vertical (1/4) t) x *
      test (Real.log X) (vertical (1/4) t))) = ∫ x in Ioo (0:ℝ) 1,
        ((((x * Real.exp (-4) - Real.exp (-4*x^(-45:ℝ))) / (1-x^2) - secondary x : ℝ)) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact kernel_height_value hx
  rw [eqn, integral_complex_ofReal (μ := volume.restrict (Ioo (0:ℝ) 1)) (f := fun x : ℝ ↦
    (x * Real.exp (-4) - Real.exp (-4*x^(-45:ℝ))) / (1-x^2) - secondary x),
    integral_sub first_integrable secondary_integrable, secondary_integral,
    sub_neg_eq_add, firstIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

end Fujii.SharpnessFortyFive
