import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveReflection
import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFivePrimeError

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open MeasureTheory Set Complex
namespace Fujii.SharpnessFortyFive

private def dualTerm (y : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  -LSeries.term signedMangoldt (1-vertical (-(1/4)) t) n * continuedTest y (vertical (-(1/4)) t)

private lemma dual_factor (y : ℝ) (n : ℕ) (t : ℝ) : dualTerm y n t =
    (-signedMangoldt n / (n:ℂ)) * continuedTest (y+Real.log n) (vertical (-(1/4)) t) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dualTerm,signedMangoldt]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : Complex.exp (Real.log (n:ℝ):ℂ) = (n:ℂ) := by norm_cast; rw [Real.exp_log hp]
  rw [dualTerm,LSeries.term_of_ne_zero hn,show (n:ℂ)=((n:ℝ):ℂ) by norm_cast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),← Complex.ofReal_log hp.le]
  simp only [continuedTest,head,Complex.ofReal_add,mul_add,Complex.exp_add,div_eq_mul_inv,← Complex.exp_neg]
  generalize (Real.log (n:ℝ):ℂ)=L at he ⊢
  rw [show ((n:ℝ):ℂ)=Complex.exp L by exact_mod_cast he.symm,← Complex.exp_neg,
    show -(L*(1-vertical (-(1*(4:ℝ)⁻¹)) t)) = -L + vertical (-(1*(4:ℝ)⁻¹)) t*L by ring,Complex.exp_add]; ring

private lemma dual_series (y t : ℝ) : HasSum (fun n ↦ dualTerm y n t) (reflected y (vertical (-(1/4)) t)) := by
  let z := 1-vertical (-(1/4)) t
  obtain ⟨hq,hv⟩ := ExplicitFormulaBridge.chi4_vonMangoldt (s:=z) (by norm_num [z])
  change Summable (LSeries.term signedMangoldt z) at hq
  change LSeries signedMangoldt z = _ at hv
  have h : HasSum (LSeries.term signedMangoldt z) (-logDeriv chi4.LFunction z) := by
    rw [show -logDeriv chi4.LFunction z = LSeries signedMangoldt z by simpa only [logDeriv_apply,neg_div] using hv.symm]
    exact hq.hasSum
  simpa only [dualTerm,reflected,z,neg_neg] using h.neg.mul_right (continuedTest y (vertical (-(1/4)) t))

private lemma dual_summable (y : ℝ) : Summable (fun n ↦ ∫ t : ℝ, ‖dualTerm y n t‖) := by
  have hs : Summable (LSeries.term signedMangoldt (5/4:ℂ)) := (ExplicitFormulaBridge.chi4_vonMangoldt (s:=5/4) (by norm_num)).1
  have hn (n : ℕ) (t : ℝ) : ‖dualTerm y n t‖ = ‖LSeries.term signedMangoldt (5/4:ℂ) n‖ * ‖continuedTest y (vertical (-(1/4)) t)‖ := by
    simp only [dualTerm,norm_mul,norm_neg,LSeries.norm_term_eq,Complex.sub_re,Complex.one_re,vertical_re]; norm_num
  simp_rw [hn,integral_const_mul]; exact hs.norm.mul_right _

private lemma dual_integral (n : ℕ) :
    (1/(2*Real.pi):ℝ) • (∫ t : ℝ, dualTerm (Real.log X) n t) =
      signedMangoldt n * (((1-Real.exp (-(4/(n:ℝ)^45)))/n : ℝ):ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dualTerm,signedMangoldt]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := negative_test_inverse (Real.log X + Real.log n)
  rw [verticalIntegral_normalized] at h
  have he : Real.exp (-(Real.log X + Real.log n)) = (n:ℝ)⁻¹ / X := by
    rw [Real.exp_neg,Real.exp_add,Real.exp_log hp,Real.exp_log X_pos]; ring
  rw [he,expKernel_at_scale,inv_pow,← div_eq_mul_inv] at h
  simp only [dual_factor,integral_const_mul,Complex.real_smul,smul_eq_mul] at h ⊢
  rw [mul_left_comm (((1/(2*Real.pi):ℝ):ℂ)) (-signedMangoldt n / (n:ℂ)), h]
  push_cast; ring


theorem dual_line_hasSum : HasSum (fun n : ℕ ↦ signedMangoldt n * (((1-Real.exp (-(4/(n:ℝ)^45)))/n : ℝ):ℂ))
    (VerticalIntegral' (reflected (Real.log X)) (-(1/4))) := by
  have hi (n : ℕ) : Integrable (dualTerm (Real.log X) n) := by
    rw [funext (dual_factor (Real.log X) n)]
    exact (continuedTest_integrable _ _ (.inl rfl)).const_mul _
  have hh := (hasSum_integral_of_summable_integral_norm hi (dual_summable (Real.log X))).const_smul (1/(2*Real.pi):ℝ)
  simpa only [verticalIntegral_normalized,dual_integral,(dual_series _ _).tsum_eq] using hh


theorem arithmetic_difference (hRH : RH4) : (VerticalIntegral' (reflected (Real.log X)) (1/4) -
    VerticalIntegral' (shiftedIntegrand 45 1 0 (Real.log X)) 2).re = (logDeriv chi4.LFunction 1).re + primeError := by
  have hs := Complex.hasSum_re (dual_line_hasSum.sub direct_line_hasSum)
  have hh : HasSum errorTerm (VerticalIntegral' (reflected (Real.log X)) (-(1/4)) -
      VerticalIntegral' (shiftedIntegrand 45 1 0 (Real.log X)) 2).re := by
    change HasSum (fun n ↦ errorTerm n) _
    simpa only [errorTerm,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_sub] using hs
  have hzero : ∑ n ∈ Finset.range 3, errorTerm n = 0 := by
    have h2 : chi4 (2 : ZMod 4) = 0 := by change ((ZMod.χ₄ (2:ZMod 4):ℤ):ℂ)=0; norm_cast
    simp [Finset.sum_range_succ,errorTerm,signedMangoldt,h2]
  have htail := (hasSum_nat_add_iff' (f:=errorTerm) 3).mpr hh
  rw [hzero,sub_zero] at htail
  have he : primeError = _ := htail.tsum_eq
  have hr := congrArg Complex.re (reflected_shift hRH (Real.log X))
  simp only [Complex.sub_re] at he hr ⊢; linarith

end Fujii.SharpnessFortyFive
