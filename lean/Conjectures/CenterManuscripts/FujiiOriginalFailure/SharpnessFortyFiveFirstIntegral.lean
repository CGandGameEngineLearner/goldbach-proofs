import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Real MeasureTheory Set
namespace Fujii.SharpnessFortyFive

private def primeWeight (x : ℝ) : ℝ := exp (-4 * x^(-45:ℝ))
private def slope (x : ℝ) : ℝ := 180 * (primeWeight x * x^(-46:ℝ))
private def integrand (x : ℝ) : ℝ := (x * exp (-4) - primeWeight x) / (1-x^2)

private lemma weight_derivative {x : ℝ} (hx : 0 < x) : HasDerivAt primeWeight (slope x) x := by
  have hd := ((Real.hasDerivAt_rpow_const (p:=(-45:ℝ)) (Or.inl hx.ne')).const_mul (-4)).exp
  convert hd using 1
  · rfl
  · unfold slope primeWeight; norm_num; ring

private lemma slope_le {x : ℝ} (hx : x ∈ Ioc 0 1) : ‖slope x‖ ≤ 180 * exp (-4) := by
  have hlog : log x ≤ 0 := log_nonpos hx.1.le hx.2
  have h := add_one_le_exp (log x * (-45))
  have he : -4 * x^(-45:ℝ) + log x * (-46) ≤ -4 := by
    rw [rpow_def_of_pos hx.1]; linarith only [h,hlog]
  have hs : 0 ≤ slope x := by unfold slope primeWeight; positivity [hx.1]
  rw [Real.norm_eq_abs, abs_of_nonneg hs, slope, primeWeight, rpow_def_of_pos hx.1 (-46), ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by norm_num)

private lemma weight_le {x : ℝ} (hx : x ∈ Ioc 0 1) : primeWeight x ≤ x * exp (-4) := by
  have hlog : log x ≤ 0 := log_nonpos hx.1.le hx.2
  have h := add_one_le_exp (log x * (-45))
  unfold primeWeight
  rw [rpow_def_of_pos hx.1, ← exp_log hx.1, ← exp_add, log_exp]
  exact exp_le_exp.mpr (by linarith only [h, hlog])

private lemma numerator_le_endpoint {x : ℝ} (hx : x ∈ Ioo 0 1) :
    x * exp (-4) - primeWeight x ≤ 179 * exp (-4) * (1-x) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a:=x) (b:=1) (f:=primeWeight) (f':=slope)
    (fun z hz ↦ (weight_derivative (hx.1.trans_le hz.1)).hasDerivWithinAt)
    (fun z hz ↦ slope_le ⟨hx.1.trans_le hz.1, hz.2.le⟩) 1 ⟨hx.2.le, le_rfl⟩
  rw [Real.norm_eq_abs, show primeWeight 1 = exp (-4) by simp [primeWeight]] at h
  linarith only [(le_abs_self _).trans h]

private lemma integrand_bounds {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 ≤ integrand x ∧ integrand x ≤ 179 * exp (-4) / (1+x) := by
  have hden : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
  unfold integrand
  refine ⟨div_nonneg (sub_nonneg.mpr (weight_le ⟨hx.1,hx.2.le⟩)) hden.le, ?_⟩
  calc
    _ ≤ (179 * exp (-4) * (1-x)) / (1-x^2) := div_le_div_of_nonneg_right (numerator_le_endpoint hx) hden.le
    _ = _ := by rw [show 1-x^2=(1-x)*(1+x) by ring]; field_simp [ne_of_gt (sub_pos.mpr hx.2),show 1+x ≠ 0 by linarith [hx.1]]

private lemma integrand_integrable : IntervalIntegrable integrand volume 0 1 := by
  have hh : IntervalIntegrable (fun _ : ℝ ↦ 179 * exp (-4)) volume 0 1 := intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hh ⊢
  have hm : Measurable integrand := by unfold integrand primeWeight; fun_prop
  refine hh.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  obtain ⟨h0,h1⟩ := integrand_bounds hx
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1.trans <| div_le_self (by positivity) (by linarith [hx.1])

private def splitPoint : ℝ := 179/180
private def primitive (x : ℝ) := -(1/2 : ℝ) * log (1-x^2)
private def early (x : ℝ) := x / (1-x^2)

private lemma early_integrable : IntervalIntegrable early volume 0 splitPoint := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (show (0:ℝ) ≤ splitPoint by norm_num [splitPoint])]
  exact continuousOn_id.div (continuousOn_const.sub (continuousOn_id.pow 2)) fun x hx ↦ by
    have hx1 : x < 1 := hx.2.trans_lt (by norm_num [splitPoint])
    change 1-x^2 ≠ 0
    nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 1+x by linarith [hx.1])]

private lemma early_integral : (∫ x in (0:ℝ)..splitPoint, early x) = (1/2)*log (32400/359) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=splitPoint) (f:=primitive) (f':=early) (fun x hx ↦ by
    rw [uIcc_of_le (show (0:ℝ) ≤ splitPoint by norm_num [splitPoint])] at hx
    have hx1 : x < 1 := hx.2.trans_lt (by norm_num [splitPoint])
    have hd : 1-x^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 1+x by linarith [hx.1])]
    have h' := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).log hd).const_mul (-(1/2:ℝ))
    convert h' using 1
    · rfl
    · dsimp [early]; ring) early_integrable
  rw [h]; norm_num [primitive,splitPoint]; rw [show (359/32400:ℝ)=(32400/359:ℝ)⁻¹ by norm_num, log_inv]; ring

private lemma log_ratio_lt : log (32400/359) < 453/100 := by
  rw [log_lt_iff_lt_exp (by norm_num), show (453/100:ℝ) = 4 + 53/100 by norm_num, exp_add]
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 53/100 by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact lt_of_lt_of_le (by norm_num : (32400/359:ℝ) < (109/2)*(33409/20000))
    (mul_le_mul exp_four_bounds.1.le (by linarith only [h]) (by norm_num) (exp_pos _).le)


def firstIntegral : ℝ := ∫ x in (0:ℝ)..1, (x * exp (-4) - exp (-4*x^(-45:ℝ))) / (1-x^2)

lemma first_integrable : IntegrableOn (fun x : ℝ ↦ (x * exp (-4) - exp (-4*x^(-45:ℝ))) / (1-x^2)) (Ioo 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp integrand_integrable


theorem firstIntegral_lt : firstIntegral < 51/1000 := by
  have hr0 : (0:ℝ) ≤ splitPoint := by norm_num [splitPoint]
  have hr1 : splitPoint ≤ 1 := by norm_num [splitPoint]
  have hi₀ : IntervalIntegrable integrand volume 0 splitPoint := integrand_integrable.mono_set (by
    rw [uIcc_of_le hr0, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hr1)
  have hi₁ : IntervalIntegrable integrand volume splitPoint 1 := integrand_integrable.mono_set (by
    rw [uIcc_of_le hr1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hr0 le_rfl)
  have h₀ := intervalIntegral.integral_mono_on_of_le_Ioo hr0 hi₀ (early_integrable.const_mul (exp (-4))) (fun x hx ↦ by
    have hx1 := hx.2.trans_le hr1
    have hd : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx1) (show 0 < 1+x by linarith [hx.1])]
    dsimp [integrand,early]; rw [← mul_div_assoc, mul_comm (exp (-4)) x]
    exact div_le_div_of_nonneg_right (sub_le_self _ (exp_pos _).le) hd.le)
  let cap := 179 * exp (-4) / (1+splitPoint)
  have h₁ := intervalIntegral.integral_mono_on_of_le_Ioo hr1 hi₁ (g:=fun _ ↦ cap) intervalIntegrable_const (fun x hx ↦ by
    apply (integrand_bounds ⟨hr0.trans_lt hx.1,hx.2⟩).2.trans
    unfold cap; gcongr; exact hx.1.le)
  rw [intervalIntegral.integral_const_mul, early_integral] at h₀
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  change (∫ x in (0:ℝ)..1, integrand x) < _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
  have h₂ := mul_lt_mul_of_pos_left log_ratio_lt (show 0 < exp (-4)*(1/2) by positivity)
  have he : exp (-4) < 2/109 := by rw [exp_neg]; exact (inv_lt_comm₀ (exp_pos _) (by norm_num)).mpr (by norm_num; linarith [exp_four_bounds.1])
  dsimp [cap,splitPoint] at h₁
  unfold splitPoint at h₀ ⊢
  calc
    _ ≤ exp (-4)*(1/2)*log (32400/359) +
        (1-179/180)*(179*exp (-4)/(1+179/180)) := add_le_add (by simpa only [mul_assoc] using h₀) h₁
    _ < exp (-4)*(1/2)*(453/100) + (1-179/180)*(179*exp (-4)/(1+179/180)) := add_lt_add_of_lt_of_le h₂ le_rfl
    _ = exp (-4)*(453/200+179/359) := by ring
    _ < (2/109)*(453/200+179/359) := mul_lt_mul_of_pos_right he (by norm_num)
    _ < _ := by norm_num

end Fujii.SharpnessFortyFive
