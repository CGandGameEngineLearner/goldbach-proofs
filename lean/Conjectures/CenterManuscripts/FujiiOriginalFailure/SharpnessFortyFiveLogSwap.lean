import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveLogIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Real Set MeasureTheory
namespace Fujii.SharpnessFortyFive
private abbrev μ₁ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

private def row (x : ℝ) := x/(1-x^2)
private def triangle (x u : ℝ) := if x^45 < u then 4*exp (-4*u)*row x else 0

def secondary (x : ℝ) := row x * (exp (-4*x^45) - exp (-4))

private lemma row_deriv {b : ℝ} (hb : b ∈ Ioo 0 1) :
    IntegrableOn row (Ioo 0 b) ∧ (∫ x in Ioo (0:ℝ) b, row x) = -(1/2)*log (1-b^2) := by
  have hn (x : ℝ) (hx : x ∈ uIcc 0 b) : 1-x^2 ≠ 0 := by
    rw [uIcc_of_le hb.1.le] at hx
    nlinarith [mul_pos (sub_pos.mpr (hx.2.trans_lt hb.2)) (show 0 < 1+x by linarith [hx.1])]
  have hi : IntervalIntegrable row volume 0 b := (continuousOn_id.div (continuousOn_const.sub (continuousOn_id.pow 2)) hn).intervalIntegrable
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hb.1.le).mp hi, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb.1.le]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=b)
    (f:=fun x : ℝ ↦ -(1/2:ℝ)*log (1-x^2)) (f':=row) (fun x hx ↦ by
      have h := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).log (hn x hx)).const_mul (-(1/2:ℝ))
      convert h using 1
      · rfl
      · dsimp [row]; ring) hi
  simpa using he

private lemma u_section {x : ℝ} (hx : x ∈ Ioo 0 1) : (∫ u in Ioo (0:ℝ) 1, triangle x u) = secondary x := by
  have hlo : 0 < x^45 := pow_pos hx.1 _
  have hhi : x^45 < 1 := pow_lt_one₀ hx.1.le hx.2 (by norm_num)
  have hs : Ioi (x^45) ∩ Ioo (0:ℝ) 1 = Ioo (x^45) 1 := by ext u; simp only [mem_inter_iff,mem_Ioi,mem_Ioo]; constructor <;> intro h <;> grind
  have he : (∫ u in x^45..1, 4*exp (-4*u)) = exp (-4*x^45)-exp (-4) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=x^45) (b:=1) (f:=fun u : ℝ ↦ -exp (-4*u))
      (f':=fun u : ℝ ↦ 4*exp (-4*u)) (fun u _ ↦ by
        convert (((hasDerivAt_id u).const_mul (-4:ℝ)).exp.neg) using 1
        · rfl
        · dsimp; ring) (by apply Continuous.intervalIntegrable; fun_prop)
    simpa only [mul_one,neg_sub_neg] using h
  have hfun : triangle x = (Ioi (x^45)).indicator (fun u : ℝ ↦ 4*exp (-4*u)*row x) := by ext u; rfl
  rw [hfun,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hs,
    integral_mul_const,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hhi.le,he,secondary,mul_comm]

private lemma x_section {u : ℝ} (hu : u ∈ Ioo 0 1) : Integrable (fun x ↦ triangle x u) μ₁ ∧
    (∫ x in Ioo (0:ℝ) 1, triangle x u) = 2*(exp (-4*u)*(-log (1-u^(2/45:ℝ)))) := by
  let b := u^(1/45:ℝ)
  have hb : b ∈ Ioo 0 1 := ⟨rpow_pos_of_pos hu.1 _,rpow_lt_one hu.1.le hu.2 (by norm_num)⟩
  have hbpow : b^45 = u := by dsimp [b]; rw [← rpow_natCast,← rpow_mul hu.1.le]; norm_num
  have hbsq : b^2 = u^(2/45:ℝ) := by dsimp [b]; rw [← rpow_natCast,← rpow_mul hu.1.le]; norm_num
  have e : (fun x ↦ triangle x u) =ᵐ[μ₁] (Ioo 0 b).indicator (fun x ↦ (4*exp (-4*u))*row x) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    have hh : x^45 < u ↔ x < b := by rw [← hbpow]; exact pow_lt_pow_iff_left₀ hx.1.le hb.1.le (by norm_num)
    simp only [triangle,Set.indicator,mem_Ioo,hx.1,true_and,hh]
  have hs : Ioo 0 b ∩ Ioo (0:ℝ) 1 = Ioo 0 b := inter_eq_self_of_subset_left (Ioo_subset_Ioo le_rfl hb.2.le)
  obtain ⟨hi,he⟩ := row_deriv hb
  constructor
  · apply Integrable.congr _ e.symm
    rw [integrable_indicator_iff measurableSet_Ioo,IntegrableOn,Measure.restrict_restrict measurableSet_Ioo,hs]
    exact hi.const_mul _
  · rw [integral_congr_ae e,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,hs,
      integral_const_mul,he,hbsq]; ring

private lemma tri_integrable : Integrable (Function.uncurry triangle) ((μ₁).prod μ₁) := by
  have hm : Measurable (Function.uncurry triangle) := by
    unfold Function.uncurry triangle row
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu; exact (x_section hu).1
  · apply (scaledLogDensity_integrable.const_mul 2).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    rw [← (x_section hu).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    have hd : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0<1+x by linarith [hx.1])]
    have h : 0 ≤ triangle x u := by unfold triangle row; split <;> positivity [hx.1]
    exact (Real.norm_of_nonneg h).symm

lemma secondary_integrable : Integrable secondary μ₁ := by
  apply tri_integrable.integral_prod_left.congr
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
  exact u_section hx


theorem secondary_integral : (∫ x in Ioo (0:ℝ) 1, secondary x) = -logIntegral := by
  have swap := integral_integral_swap tri_integrable
  have left : (∫ x in Ioo (0:ℝ) 1, ∫ u in Ioo (0:ℝ) 1, triangle x u) = ∫ x in Ioo (0:ℝ) 1, secondary x := by
    apply integral_congr_ae; filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx; exact u_section hx
  have right : (∫ u in Ioo (0:ℝ) 1, ∫ x in Ioo (0:ℝ) 1, triangle x u) =
      2*(∫ u in (0:ℝ)..1, exp (-4*u)*(-log (1-u^(2/45:ℝ)))) := by
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,← integral_const_mul]
    apply integral_congr_ae; filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu; exact (x_section hu).2
  rw [← left,swap,right]
  let density := fun u : ℝ ↦ exp (-4*u)*(-log (1-u^(2/45:ℝ)))
  have scale := intervalIntegral.integral_comp_div (a:=(0:ℝ)) (b:=4) density (c:=4) (by norm_num)
  simp only [zero_div,div_self (by norm_num : (4:ℝ)≠0),smul_eq_mul] at scale
  have diff : (∫ t in (0:ℝ)..4, exp (-t)*log (1-(t/4)^(2/45:ℝ))) = -(∫ t in (0:ℝ)..4, density (t/4)) := by
    rw [← intervalIntegral.integral_neg]; apply intervalIntegral.integral_congr
    intro t _; dsimp [density]; rw [show -4*(t/4) = -t by ring]; ring
  unfold logIntegral; rw [diff,scale]; dsimp [density]; ring

lemma secondary_eq (x : ℝ) : secondary x = x/(1-x^2)*(exp (-4*x^45)-exp (-4)) := rfl

end Fujii.SharpnessFortyFive
