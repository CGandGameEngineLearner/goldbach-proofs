import Conjectures.CenterManuscripts.FujiiOriginalFailure.SharpnessFortyFiveMellin
import Mathlib.Analysis.Complex.RemovableSingularity

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology Interval
namespace Fujii.SharpnessFortyFive


def head (y : ℝ) (s : ℂ) : ℂ := 45 * mellinSymbol 45 1 (s+45) * Complex.exp (s*y)

def continuedTest (y : ℝ) (s : ℂ) := head y s / s

lemma head_gamma (y : ℝ) {s : ℂ} (hs : -45 < s.re) :
    head y s = Complex.Gamma (1+s/45) * Complex.exp (s*y) := by
  rw [head,mellinSymbol_one (by norm_num) (show 0 < (s+45).re by simp; linarith), show ((45:ℝ):ℂ)=45 by norm_num,
    show (s+45:ℂ)/45=1+s/45 by ring]; ring

@[simp] lemma head_zero (y : ℝ) : head y 0 = 1 := by rw [head_gamma y (by norm_num)]; simp

lemma continuedTest_eq (y : ℝ) {s : ℂ} (hs : 0 < s.re) : continuedTest y s = test y s := by
  have hne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hne' : s/45 ≠ 0 := div_ne_zero hne (by norm_num)
  rw [continuedTest,head_gamma y (by linarith),add_comm,Complex.Gamma_add_one _ hne',test,
    mellinSymbol_one (by norm_num) hs, show ((45:ℝ):ℂ)=45 by norm_num]; field_simp

lemma head_diff (y : ℝ) {s : ℂ} (hs : -45 < s.re) : DifferentiableAt ℂ (head y) s := by
  have h := (analyticOnNhd_mellinSymbol (by norm_num : (0:ℝ)<45) 1 (s+45)
    (show 0 < (s+45).re by simp; linarith)).differentiableAt.comp s (differentiableAt_id.add_const 45)
  exact (h.const_mul (45:ℂ)).mul ((differentiableAt_id.mul_const (y:ℂ)).cexp)

lemma head_bound (y : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Icc (-(1/4:ℝ)) (1/4), ∀ t : ℝ,
    ‖head y (vertical σ t)‖ ≤ C / (1+|t|)^k := by
  obtain ⟨C,hC,h⟩ := mellinSymbol_polyBound_box (a₀:=45) (a₁:=45) (r₀:=1) (r₁:=1) (l:=44) (b:=46)
    (by norm_num) one_pos (by norm_num) k
  refine ⟨45*C*Real.exp |y|, by positivity, fun σ hσ t ↦ ?_⟩
  have hσ' : σ+45 ∈ Icc (44:ℝ) 46 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have he : σ*y ≤ |y| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [hσ.1],by linarith [hσ.2]⟩))
  rw [head, norm_mul, norm_mul, show vertical σ t + 45 = vertical (σ+45) t by unfold vertical; push_cast; ring,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, vertical_re]
  rw [show ‖(45:ℂ)‖=(45:ℝ) by norm_num]
  calc _ ≤ 45*(C/(1+|t|)^k)*Real.exp |y| := by gcongr; exact h 45 ⟨le_rfl,le_rfl⟩ 1 ⟨le_rfl,le_rfl⟩ _ hσ' t
       _ = _ := by ring

lemma quotient_line_integrable {H : ℂ → ℂ} {C σ : ℝ} (hσ : |σ| = 1/4)
    (hd : ∀ s : ℂ, s.re = σ → DifferentiableAt ℂ H s)
    (hb : ∀ t : ℝ, ‖H (vertical σ t)‖ ≤ C/(1+|t|)^2) :
    Integrable (fun t ↦ H (vertical σ t) / vertical σ t) := by
  have hn (t : ℝ) : 1/4 ≤ ‖vertical σ t‖ := by rw [← hσ]; simpa using Complex.abs_re_le_norm (vertical σ t)
  have hc : Continuous (fun t ↦ H (vertical σ t) / vertical σ t) := by
    apply continuous_iff_continuousAt.mpr; intro t
    exact (((hd _ (by simp)).div differentiableAt_id (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hn t)))).continuousAt).comp (f := vertical σ)
      (show ContinuousAt (vertical σ) t by unfold vertical; fun_prop)
  have hi : Integrable (fun t : ℝ ↦ (1+‖t‖)^(-(2:ℝ))) := integrable_one_add_norm (by norm_num)
  refine (hi.const_mul (4*C)).mono' hc.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [norm_div, Real.norm_eq_abs,Real.rpow_neg (by positivity),Real.rpow_two]
  calc _ ≤ (C/(1+|t|)^2)/(1/4) := div_le_div₀ ((norm_nonneg _).trans (hb t)) (hb t) (by norm_num) (hn t)
       _ = _ := by ring


theorem shift_head {H : ℂ → ℂ} (hd : ∀ s : ℂ, s.re ∈ Icc (-(1/4:ℝ)) (1/4) → DifferentiableAt ℂ H s)
    (hb : ∃ C : ℝ, ∀ σ ∈ Icc (-(1/4:ℝ)) (1/4), ∀ t : ℝ, ‖H (vertical σ t)‖ ≤ C/(1+|t|)^2) :
    VerticalIntegral' (fun s ↦ H s / s) (1/4) - VerticalIntegral' (fun s ↦ H s / s) (-(1/4)) = H 0 := by
  let l : ℝ := -(1/4); let b : ℝ := 1/4
  let f := fun s : ℂ ↦ H s/s
  have hle : l ≤ b := by norm_num [l,b]
  obtain ⟨C,hC⟩ := hb
  have hi (σ : ℝ) (hs : σ = l ∨ σ = b) : Integrable (fun t ↦ f (vertical σ t)) := by
    have hm : σ ∈ Icc l b := by rcases hs with rfl | rfl <;> exact ⟨by first | rfl | exact hle, by first | rfl | exact hle⟩
    exact quotient_line_integrable (by rcases hs with rfl | rfl <;> norm_num [l,b]) (fun s h ↦ hd _ (h ▸ hm)) (hC _ hm)
  have hlim : Tendsto (fun T : ℝ ↦ C*(1+T)^(-(2:ℝ))*|b-l|) atTop (𝓝 0) := by
    have hp := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [Function.comp_def] using (hp.const_mul C).mul_const |b-l|
  have hor (T : ℝ) (hT : 1 ≤ |T|) : ‖HIntegral f l b T‖ ≤ C*(1+|T|)^(-(2:ℝ))*|b-l| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    have hS := uIoc_subset_uIcc hσ
    rw [uIcc_of_le hle] at hS
    change ‖H (vertical σ T) / vertical σ T‖ ≤ _
    rw [norm_div, Real.rpow_neg (by positivity), Real.rpow_two,← div_eq_mul_inv]
    exact (div_le_self (norm_nonneg _) (hT.trans (by simpa using Complex.abs_im_le_norm (vertical σ T)))).trans (hC _ hS _)
  have top : Tendsto (fun T : ℝ ↦ HIntegral f l b T) atTop (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    simpa [abs_of_pos (by linarith : 0<T)] using hor T (ht.trans (le_abs_self _))) hlim
  have bot : Tendsto (fun T : ℝ ↦ HIntegral f l b (-T)) atTop (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    simpa [abs_of_pos (by linarith : 0<T)] using hor (-T) (by simpa using ht.trans (le_abs_self T))) hlim
  have vl := (intervalIntegral_tendsto_integral (hi l (.inl rfl)) tendsto_neg_atTop_atBot tendsto_id).const_smul I
  have vb := (intervalIntegral_tendsto_integral (hi b (.inr rfl)) tendsto_neg_atTop_atBot tendsto_id).const_smul I
  have hrect : Tendsto (fun T : ℝ ↦ RectangleIntegral' f (vertical l (-T)) (vertical b T)) atTop
      (𝓝 (VerticalIntegral' f b - VerticalIntegral' f l)) := by
    have h := (((bot.sub top).add vb).sub vl).const_smul (1/(2*(Real.pi:ℂ)*I))
    simp only [RectangleIntegral',RectangleIntegral,vertical_re,vertical_im,VIntegral,VerticalIntegral',VerticalIntegral,smul_sub]
    simpa only [vertical,sub_self,zero_add,smul_sub,id_eq] using h
  apply tendsto_nhds_unique hrect
  apply tendsto_const_nhds.congr' ; filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  symm
  have him : -T ≤ T := by linarith
  have hmem : Rectangle (vertical l (-T)) (vertical b T) ∈ 𝓝 (0:ℂ) := by
    rw [rectangle_mem_nhds_iff,mem_reProdIm]; simp [uIoo_of_le hle,uIoo_of_le him,l,b,ht]
  apply ResidueTheoremOnRectangleWithSimplePole (g := dslope H 0) (by simpa using hle) (by simpa using him) hmem
  · apply (Complex.differentiableOn_dslope hmem).mpr
    intro s hs; apply (hd s ?_).differentiableWithinAt
    change s.re ∈ Icc l b
    have hh : s.re ∈ uIcc (vertical l (-T)).re (vertical b T).re := hs.1
    simpa only [vertical_re,uIcc_of_le hle] using hh
  · intro s hs
    have hn : s ≠ 0 := hs.2
    rw [Pi.sub_apply,dslope_of_ne _ hn,slope_def_field,sub_zero]; dsimp [f]; ring

lemma continuedTest_integrable (y : ℝ) (σ : ℝ) (hs : σ = -(1/4) ∨ σ = 1/4) :
    Integrable (fun t ↦ continuedTest y (vertical σ t)) := by
  obtain ⟨C,_,h⟩ := head_bound y 2
  rcases hs with rfl|rfl <;> apply quotient_line_integrable (by norm_num) (fun s h ↦ head_diff y (by rw [h]; norm_num))
  all_goals exact h _ (by constructor <;> norm_num)

theorem negative_test_inverse (y : ℝ) : VerticalIntegral' (continuedTest y) (-(1/4)) =
    (expKernel 45 (Real.exp (-y)) : ℂ) - 1 := by
  obtain ⟨C,_,h⟩ := head_bound y 2
  have he := shift_head (fun s hs ↦ head_diff y (by linarith [hs.1])) ⟨C,h⟩
  change VerticalIntegral' (continuedTest y) (1/4) - _ = _ at he
  have he' : VerticalIntegral' (continuedTest y) (1/4) = VerticalIntegral' (test y) (1/4) := by
    simp only [verticalIntegral_normalized]; congr 2; funext t; exact continuedTest_eq y (by norm_num)
  change VerticalIntegral' (continuedTest y) (1/4) - VerticalIntegral' (continuedTest y) (-(1/4)) = head y 0 at he
  rw [he',test_inverse y (by norm_num),head_zero] at he; linear_combination -he

end Fujii.SharpnessFortyFive
