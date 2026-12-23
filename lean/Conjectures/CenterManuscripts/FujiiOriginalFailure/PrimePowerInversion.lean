import Conjectures.CenterManuscripts.FujiiOriginalFailure.InfiniteShift
import Conjectures.CenterManuscripts.FujiiOriginalFailure.MellinShift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology
namespace Fujii


def signedMangoldt (n : ℕ) : ℂ := chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)


def dampedMangoldtTerm (a r y : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  signedMangoldt n * (Real.exp (-Real.log n * u) : ℂ) * inverseKernel a r (n / Real.exp y)


theorem verticalIntegral_normalized (f : ℂ → ℂ) (σ : ℝ) :
    VerticalIntegral' f σ = (1 / (2*Real.pi) : ℝ) • ∫ t : ℝ, f (vertical σ t) := by
  rw [VerticalIntegral', VerticalIntegral, smul_smul, Complex.real_smul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

private def lineTerm (a r u y : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term signedMangoldt (vertical (2+u) t) n * mellinSymbol a r (vertical 2 t) *
    Complex.exp (vertical 2 t*y)

private theorem lineTerm_factor (a r u y : ℝ) (n : ℕ) (t : ℝ) :
    lineTerm a r u y n t =
      (signedMangoldt n * (Real.exp (-Real.log n * u) : ℂ)) *
        inverseIntegrand a r (n / Real.exp y) (vertical 2 t) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lineTerm, signedMangoldt]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hx := div_pos hn' (Real.exp_pos y)
  rw [lineTerm,LSeries.term_of_ne_zero hn, ← vertical_add_real, div_eq_mul_inv,
    ← Complex.cpow_neg, inverseIntegrand,
    show (n:ℂ) = ((n:ℝ):ℂ) by norm_cast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn'.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hn'.le, ← Complex.ofReal_log hx.le,
    Real.log_div hn'.ne' (Real.exp_pos y).ne', Real.log_exp, Complex.ofReal_sub,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  generalize (Real.log (n:ℝ):ℂ) = L
  generalize vertical 2 t = s
  generalize mellinSymbol a r s = m
  rw [show L * -(s+(u:ℂ)) = -L*(u:ℂ) + -L*s by ring,
    show (L-(y:ℂ))*(-s) = -L*s + s*y by ring, Complex.exp_add, Complex.exp_add]
  ring

private lemma lineTerm_norm (a r u y : ℝ) (n : ℕ) (t : ℝ) :
    ‖lineTerm a r u y n t‖ = ‖LSeries.term signedMangoldt (vertical (2+u) 0) n‖ *
      ‖mellinSymbol a r (vertical 2 t)‖ * Real.exp (2*y) := by
  simp only [lineTerm, norm_mul, LSeries.norm_term_eq, vertical_re, Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem lineTerm_integrable {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u y : ℝ) (n : ℕ) :
    Integrable (lineTerm a r u y n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hz : lineTerm a r u y 0 = 0 := by funext t; simp [lineTerm]
    rw [hz]; exact integrable_zero _ _ _
  rw [funext (lineTerm_factor a r u y n)]
  apply Integrable.const_mul
  exact inverseIntegrand_verticalIntegrable ha hr (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (Real.exp_pos y)) (by norm_num)

private theorem lineTerm_summable_norm_integral (a r : ℝ) {u : ℝ} (hu : 0 ≤ u) (y : ℝ) :
    Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖lineTerm a r u y n t‖) := by
  have hs : Summable (LSeries.term signedMangoldt (vertical (2+u) 0)) :=
    (ExplicitFormulaBridge.chi4_vonMangoldt (by simp only [vertical_re]; linarith : 1 < (vertical (2+u) 0).re)).1
  simp_rw [lineTerm_norm,integral_mul_const,integral_const_mul]
  exact (hs.norm.mul_right _).mul_right _

private theorem lineTerm_hasSum (a r y t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun n ↦ lineTerm a r u y n t) (shiftedIntegrand a r u y (vertical 2 t)) := by
  have hs : 1 < (vertical (2+u) t).re := by rw [vertical_re]; linarith
  obtain ⟨hq,hv⟩ := ExplicitFormulaBridge.chi4_vonMangoldt hs
  have h : HasSum (LSeries.term signedMangoldt (vertical (2+u) t)) (-logDeriv chi4.LFunction (vertical (2+u) t)) := by
    change Summable (LSeries.term signedMangoldt (vertical (2+u) t)) at hq
    change LSeries signedMangoldt (vertical (2+u) t) = _ at hv
    have hval : LSeries signedMangoldt (vertical (2+u) t) = -logDeriv chi4.LFunction (vertical (2+u) t) := by
      simpa only [logDeriv_apply,neg_div] using hv
    exact hval ▸ (show HasSum _ (LSeries signedMangoldt (vertical (2+u) t)) from hq.hasSum)
  simpa only [lineTerm,shiftedIntegrand,vertical_add_real] using (h.mul_right (mellinSymbol a r (vertical 2 t))).mul_right (Complex.exp (vertical 2 t*y))

private theorem lineTerm_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u y : ℝ) (n : ℕ) :
    (1/(2*Real.pi) : ℝ) • (∫ t : ℝ, lineTerm a r u y n t) = dampedMangoldtTerm a r y n u := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lineTerm,dampedMangoldtTerm,signedMangoldt]
  have hx : 0 < (n:ℝ)/Real.exp y := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (Real.exp_pos y)
  simp_rw [lineTerm_factor, integral_const_mul, dampedMangoldtTerm,
    inverseKernel_eq_line (σ:=2) ha hr hx (by norm_num), mellinInv, inverseIntegrand,
    Complex.real_smul, smul_eq_mul, vertical]
  ring



theorem dampedMangoldt_hasSum {a r u : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : 0 ≤ u) (y : ℝ) :
    HasSum (fun n : ℕ ↦ dampedMangoldtTerm a r y n u)
      (VerticalIntegral' (shiftedIntegrand a r u y) 2) := by
  have hh := (hasSum_integral_of_summable_integral_norm (lineTerm_integrable ha hr u y)
    (lineTerm_summable_norm_integral a r hu y)).const_smul (1/(2*Real.pi) : ℝ)
  simp only [verticalIntegral_normalized]
  simpa only [lineTerm_integral ha hr, (lineTerm_hasSum a r y _ hu).tsum_eq] using hh

end Fujii
