import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassArchimedean
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveContour
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassIdentity

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set
open GBLinnikMajorAnalyticCompletedZeros.Primitive
namespace Fujii.SharpnessFortyFive

private lemma beta_ne (hRH : RH4) {z : ℂ} (hp : 0 < z.re) (hz : z.re ≠ 1/2) : chi4.LFunction z ≠ 0 := by
  by_cases h : 1 ≤ z.re
  · exact ExplicitFormulaBridge.chi4_nonzero_of_one_le_re h
  · exact fun e ↦ hz (hRH z hp (lt_of_not_ge h) e)

private lemma completed_relation (z : ℂ) : -logDeriv betaCompletion (1-z) = logDeriv betaCompletion z := by
  have hd := completion_differentiable chi4 chi4_ne_one
  have hL := (hd (1-z)).hasDerivAt.comp z ((hasDerivAt_id z).const_sub 1)
  have hR := (hd z).hasDerivAt.const_mul chi4.rootNumber
  have hL' : HasDerivAt (fun w : ℂ ↦ chi4.rootNumber * betaCompletion w) (-(deriv betaCompletion (1-z))) z := by
    simpa only [Function.comp_def, id_eq, mul_neg, mul_one, betaCompletion_reflect] using hL
  rw [logDeriv_apply, logDeriv_apply, ← neg_div, hL'.unique hR, betaCompletion_reflect,
    mul_div_mul_left _ _ (DirichletCharacter.rootNumber_ne_zero ExplicitFormulaBridge.chi4_isPrimitive)]

private lemma decomposed (hRH : RH4) {z : ℂ} (hp : 0 < z.re) (hz : z.re ≠ 1/2) :
    logDeriv betaCompletion z = Complex.log 4 / 2 +
      (-Complex.log (Real.pi:ℂ) + digamma ((z+1)/2))/2 + logDeriv chi4.LFunction z := by
  have hc : chi4.completedLFunction z ≠ 0 := by
    intro h
    exact beta_ne hRH hp hz (by rw [chi4.LFunction_eq_completed_div_gammaFactor z (.inr (by decide)),h,zero_div])
  have ho : chi4.Odd := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]; norm_num
  rw [GBLinnikWeilRightDecomp.log_deriv_normalized_nonzero chi4 chi4_ne_one hp hc,
    GBLinnikWeilRightDecomp.logDeriv_gammaFactor_eq_digamma (GBLinnikWeilRightDecomp.gamma_nonzero chi4 hp),if_neg ho.not_even]; norm_num

lemma reflect_quarter (hRH : RH4) {s : ℂ} (hs : s.re = 1/4) :
    -logDeriv chi4.LFunction s = logDeriv chi4.LFunction (1-s) + (Real.log (4/Real.pi):ℂ) +
      (digamma ((s+1)/2) + digamma (((1-s)+1)/2))/2 := by
  have hr := completed_relation s
  rw [decomposed hRH (z:=1-s) (by norm_num [hs]) (by norm_num [hs]),
    decomposed hRH (z:=s) (by rw [hs]; norm_num) (by rw [hs]; norm_num)] at hr
  rw [Real.log_div (by norm_num) Real.pi_ne_zero, Complex.ofReal_sub,Complex.ofReal_log (by norm_num),
    Complex.ofReal_log Real.pi_nonneg,Complex.ofReal_ofNat]; linear_combination hr


def reflected (y : ℝ) (s : ℂ) := logDeriv chi4.LFunction (1-s) * continuedTest y s

private def reflectedHead (y : ℝ) (s : ℂ) := logDeriv chi4.LFunction (1-s) * head y s

private lemma reflected_diff (hRH : RH4) (y : ℝ) {s : ℂ} (h : s.re ∈ Icc (-(1/4:ℝ)) (1/4)) :
    DifferentiableAt ℂ (reflectedHead y) s := by
  have hr : (1-s).re = 1-s.re := by simp
  have hb := analyticAt_beta (1-s)
  have hn := beta_ne hRH (z:=1-s) (by rw [hr]; linarith [h.2]) (by rw [hr]; linarith [h.2])
  have hd : DifferentiableAt ℂ (logDeriv chi4.LFunction) (1-s) := (hb.deriv.div hb hn).differentiableAt
  exact (hd.comp s ((hasDerivAt_id s).const_sub 1).differentiableAt).mul (head_diff y (by linarith [h.1]))

private lemma reflected_bound (hRH : RH4) (y : ℝ) : ∃ C : ℝ, ∀ σ ∈ Icc (-(1/4:ℝ)) (1/4), ∀ t : ℝ,
    ‖reflectedHead y (vertical σ t)‖ ≤ C / (1+|t|)^2 := by
  obtain ⟨B,_,hb⟩ := beta_logDeriv_polyBound 4 (by norm_num)
  obtain ⟨A,_,ha⟩ := head_bound y 4
  refine ⟨B*A,fun σ hσ t ↦ ?_⟩
  have hrt : 1-vertical σ t = vertical (1-σ) (-t) := Complex.ext (by simp) (by simp)
  have hn := hb (σ:=1-σ) (t:=-t) (η:=1/4) ⟨by linarith [hσ.2],by linarith [hσ.1]⟩ (by norm_num)
    (by rw [abs_neg]; linarith [abs_nonneg t]) (fun ρ ↦ by
      apply le_trans _ (Complex.abs_re_le_norm _)
      simp only [Complex.sub_re,vertical_re,re_stripZero hRH]
      exact (by linarith [hσ.2] : 1/4 ≤ 1-σ-1/2).trans (le_abs_self _))
  rw [abs_neg] at hn
  rw [reflectedHead,hrt,norm_mul]
  refine (mul_le_mul hn (ha σ hσ t) (norm_nonneg _) ((norm_nonneg _).trans hn)).trans_eq ?_
  field_simp [show (1+|t|) ≠ 0 by positivity] <;> ring

private lemma reflected_quot (y : ℝ) (s : ℂ) : reflected y s = reflectedHead y s / s := by
  unfold reflected reflectedHead continuedTest; ring

lemma reflected_integrable (hRH : RH4) (y : ℝ) : Integrable (fun t ↦ reflected y (vertical (1/4) t)) := by
  obtain ⟨C,h⟩ := reflected_bound hRH y
  simp_rw [reflected_quot]
  exact quotient_line_integrable (by norm_num) (fun z hz ↦ reflected_diff hRH y (by rw [hz]; constructor <;> norm_num))
    (h _ (by constructor <;> norm_num))


theorem reflected_shift (hRH : RH4) (y : ℝ) : VerticalIntegral' (reflected y) (1/4) -
    VerticalIntegral' (reflected y) (-(1/4)) = logDeriv chi4.LFunction 1 := by
  have h := shift_head (H:=reflectedHead y) (fun _ ↦ reflected_diff hRH y) (reflected_bound hRH y)
  rw [show reflected y = fun s ↦ reflectedHead y s / s from funext (reflected_quot y),h]
  simp only [reflectedHead,sub_zero,head_zero,mul_one]

end Fujii.SharpnessFortyFive
