import Conjectures.Goldbach.F8Direct.EMOrderLift
import Conjectures.Goldbach.F8Direct.HurwitzEMBase

namespace F8Direct.EM10
open Finset Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem boundarySum_two (s : ℂ) (a : ℝ) (M : ℕ) :
    boundarySum 2 s a M =
      (1/2 : ℂ)*(((M : ℝ)+a : ℝ) : ℂ)^(-s) -
      (1/12 : ℂ)*s*(((M : ℝ)+a : ℝ) : ℂ)^(-s-1) := by
  norm_num [boundarySum, Finset.sum_Icc_succ_top, powerDerivative,
    bernoulliKernel_one, sawtooth_natCast, bernoulliKernel_two_natCast,
    Algebra.smul_def, ascPochhammer_succ_eval]
  ring

theorem kernelDerivative_two (s : ℂ) (a x : ℝ) :
    kernelDerivative 2 s a x =
      (s*(s+1))*((bernoulliKernel 2 x : ℂ)*((x+a : ℝ) : ℂ)^(-s-2)) := by
  norm_num [kernelDerivative, powerDerivative, Algebra.smul_def,
    ascPochhammer_succ_eval]
  ring

theorem hurwitzZeta_eq_second_correction {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (M : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      (∑ n ∈ Finset.Icc 0 M, ((n : ℂ)+a)^(-s)) -
      ((M : ℂ)+a)^(1-s)/(1-s) + tailCorrection 2 s a M := by
  have h := hurwitzZeta_eq_eulerMaclaurin_second_order_of_re_gt_neg_one
    ha M (by linarith : -1 < s.re) hs1
  rw [tailCorrection, boundarySum_two]
  simp_rw [kernelDerivative_two]
  rw [integral_const_mul]
  have hcast : (((M : ℝ)+a : ℝ) : ℂ) = (M : ℂ)+a := by push_cast; rfl
  rw [hcast]
  norm_num only [show (-1 : ℝ)^(2+1) = -1 by norm_num, neg_smul, one_smul]
  linear_combination h

theorem hurwitzZeta_eq_higher_correction {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {M l : ℕ} (hM : 0 < M) (hl : 2 ≤ l) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      (∑ n ∈ Finset.Icc 0 M, ((n : ℂ)+a)^(-s)) -
      ((M : ℂ)+a)^(1-s)/(1-s) + tailCorrection l s a M := by
  rw [tailCorrection_eq hs (le_of_lt ha.1) hl (by norm_num : 2 ≤ 2) hM]
  exact hurwitzZeta_eq_second_correction ha M hs hs1

theorem hurwitzZeta_eq_order_ten {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s =
      (∑ n ∈ Finset.Icc (0 : ℕ) 400, ((n : ℂ)+a)^(-s)) -
      ((400 : ℂ)+a)^(1-s)/(1-s) - boundarySum 10 s a 400 -
      (∫ x in Set.Ioi (400 : ℝ), kernelDerivative 10 s a x) := by
  have h := hurwitzZeta_eq_higher_correction ha (by norm_num : 0 < 400)
    (by norm_num : 2 ≤ 10) hs hs1
  norm_num [tailCorrection] at h
  linear_combination h

end
end F8Direct.EM10
