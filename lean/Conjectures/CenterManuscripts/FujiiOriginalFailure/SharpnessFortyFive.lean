import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveArithmetic
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveGammaValue
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassBound

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory
namespace Fujii.SharpnessFortyFive

private lemma quarter_integral (hRH : RH4) :
    VerticalIntegral' (shiftedIntegrand 45 1 0 (Real.log X)) (1/4) =
      VerticalIntegral' (reflected (Real.log X)) (1/4) +
      ((Real.exp (-4) * (Real.log (4/Real.pi) - Real.eulerMascheroniConstant) : ℝ) : ℂ) +
      ((firstIntegral + logIntegral : ℝ) : ℂ) := by
  let y := Real.log X
  let b := Real.log (4/Real.pi) - Real.eulerMascheroniConstant
  have point (t : ℝ) : shiftedIntegrand 45 1 0 y (vertical (1/4) t) =
      reflected y (vertical (1/4) t) + (b : ℂ) * test y (vertical (1/4) t) +
      arch (vertical (1/4) t) * test y (vertical (1/4) t) := by
    let s := vertical (1/4) t
    have hs : s.re = 1/4 := vertical_re ..
    have hp : 0 < s.re := by rw [hs]; norm_num
    change shiftedIntegrand 45 1 0 y s = reflected y s + (b:ℂ) * test y s + arch s * test y s
    rw [shiftedIntegrand, Complex.ofReal_zero, add_zero, mul_assoc]
    change -logDeriv chi4.LFunction s * test y s = _
    rw [reflect_quarter hRH hs, reflected, continuedTest_eq y hp]
    dsimp only [b, arch]
    push_cast; ring
  have hr := reflected_integrable hRH y
  have hb : Integrable (fun t ↦ (b:ℂ) * test y (vertical (1/4) t)) :=
    (test_integrable y (by norm_num : (0:ℝ) < 1/4)).const_mul _
  have hrb : Integrable (fun t ↦ reflected y (vertical (1/4) t) + (b:ℂ) * test y (vertical (1/4) t)) := hr.add hb
  calc
    _ = lineValue (fun t ↦ shiftedIntegrand 45 1 0 y (vertical (1/4) t)) := (lineValue_vertical _ _).symm
    _ = lineValue (fun t ↦ reflected y (vertical (1/4) t) + (b:ℂ) * test y (vertical (1/4) t) +
          arch (vertical (1/4) t) * test y (vertical (1/4) t)) := congrArg lineValue (funext point)
    _ = _ := by
      rw [lineValue_add hrb (arch_integrable y), lineValue_add hr hb, lineValue_vertical, lineValue_const_mul]
      dsimp only [y, b]
      rw [test_at_scale, arch_at_scale, Complex.ofReal_mul, mul_comm (Real.exp (-4) : ℂ)]


theorem spectral_identity (hRH : RH4) :
    -(Real.sqrt X) * EffectiveAssembly.oscillation 45 (Real.log X) =
      (logDeriv chi4.LFunction 1).re + Real.exp (-4) * (Real.log (4/Real.pi) - Real.eulerMascheroniConstant) +
      firstIntegral + logIntegral + primeError := by
  rw [spectral_line_difference hRH, quarter_integral hRH]
  have he := arithmetic_difference hRH
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at he ⊢
  linarith only [he]


theorem neg_scaled_oscillation_lt (hRH : RH4) :
    -(Real.sqrt X) * EffectiveAssembly.oscillation 45 (Real.log X) < -(991/1000) := by
  rw [spectral_identity hRH]
  have he := (le_abs_self primeError).trans_lt primeError_abs_lt
  linarith only [beta_logDeriv_one_re_lt_quarter, conductor_term_neg, firstIntegral_lt, logIntegral_lt, he]


theorem scaled_spectral_gap_gt (hRH : RH4) :
    3 / 500 < Real.sqrt X * (EffectiveAssembly.oscillation 45 (Real.log X) - EffectiveAssembly.squareMean 45) := by
  rw [mul_sub]
  linarith only [neg_scaled_oscillation_lt hRH, squareMean_scaled_lt]


theorem positive_spectral_witness (hRH : RH4) :
    EffectiveAssembly.squareMean 45 < EffectiveAssembly.oscillation 45 (Real.log X) := by
  apply (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr X_pos)).mp
  have hgap := scaled_spectral_gap_gt hRH
  rw [mul_sub] at hgap
  linarith only [hgap]

end Fujii.SharpnessFortyFive
