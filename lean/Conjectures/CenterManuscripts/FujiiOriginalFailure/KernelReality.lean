import Conjectures.CenterManuscripts.FujiiOriginalFailure.MellinShift
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace Fujii


theorem logGamma_conj {z : ℂ} (hz : 0 < z.re) : logGamma (conj z) = conj (logGamma z) := by
  let f : ℂ → ℂ := fun w => logGamma (conj w)
  let g : ℂ → ℂ := fun w => conj (logGamma w)
  have hmaps : MapsTo conj rightHalfPlane rightHalfPlane := fun _ hw => hw
  have hf : ContinuousOn f rightHalfPlane :=
    continuousOn_logGamma.comp continuous_conj.continuousOn hmaps
  have hg : ContinuousOn g rightHalfPlane := continuous_conj.comp_continuousOn continuousOn_logGamma
  have hc : Convex ℝ rightHalfPlane := convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0
  apply Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hc.isPreconnected hf hg (a := 1)
    _ (by norm_num [rightHalfPlane]) _ hz
  · intro w hw
    apply Subtype.ext
    change Complex.exp (logGamma (conj w)) = Complex.exp (conj (logGamma w))
    rw [exp_logGamma (hmaps hw), Complex.exp_conj, exp_logGamma hw, Complex.Gamma_conj]
  · simp [f, g]


theorem mellinSymbol_conj {a : ℝ} (ha : 0 < a) (r : ℝ) {s : ℂ} (hs : 0 < s.re) :
    mellinSymbol a r (conj s) = conj (mellinSymbol a r s) := by
  have hpos : 0 < (s / (a : ℂ)).re := by simpa using div_pos hs ha
  have hdiv : conj s / (a : ℂ) = conj (s / (a : ℂ)) := by simp
  simp only [mellinSymbol, ← Complex.exp_conj, map_mul, map_sub, Complex.conj_ofReal,
    hdiv, logGamma_conj hpos]


theorem inverseIntegrand_conj {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (r : ℝ)
    {s : ℂ} (hs : 0 < s.re) :
    inverseIntegrand a r x (conj s) = conj (inverseIntegrand a r x s) := by
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact Real.pi_ne_zero.symm
  have hpow : (x : ℂ) ^ (-conj s) = conj ((x : ℂ) ^ (-s)) := by
    simpa only [map_neg, Complex.conj_ofReal] using Complex.cpow_conj (x : ℂ) (-s) harg
  simp only [inverseIntegrand, map_mul, hpow, mellinSymbol_conj ha r hs]


theorem mellinInv_symbol_conj {a r x σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x)
    (hσ : 0 < σ) : conj (mellinInv σ (mellinSymbol a r) x) = mellinInv σ (mellinSymbol a r) x := by
  let f : ℝ → ℂ := fun t => inverseIntegrand a r x (vertical σ t)
  have hreflect (t : ℝ) : conj (f t) = f (-t) := by
    have hline : conj (vertical σ t) = vertical σ (-t) := by simp [vertical]
    change conj (inverseIntegrand a r x (vertical σ t)) = _
    rw [← inverseIntegrand_conj ha hx r (by simpa using hσ), hline]
  have hcomm : conj (∫ t, f t) = ∫ t, conj (f t) :=
    (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      (inverseIntegrand_verticalIntegrable ha hr hx hσ)).symm
  have hfix : conj (∫ t, f t) = ∫ t, f t := by
    rw [hcomm]
    simp_rw [hreflect]
    exact integral_neg_eq_self f volume
  change conj ((1 / (2 * Real.pi)) • ∫ t, f t) = (1 / (2 * Real.pi)) • ∫ t, f t
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, hfix]


theorem inverseKernel_im_eq_zero {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    (inverseKernel a r x).im = 0 :=
  Complex.conj_eq_iff_im.mp (mellinInv_symbol_conj ha hr hx one_pos)


theorem ofReal_re_inverseKernel {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    ((inverseKernel a r x).re : ℂ) = inverseKernel a r x :=
  Complex.conj_eq_iff_re.mp (mellinInv_symbol_conj ha hr hx one_pos)

end Fujii
