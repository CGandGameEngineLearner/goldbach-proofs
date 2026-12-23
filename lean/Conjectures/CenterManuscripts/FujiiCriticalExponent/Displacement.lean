import Conjectures.CenterManuscripts.FujiiCriticalExponent.Tail
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Line
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Conjectures.CenterManuscripts.FujiiOriginalFailure.EffectiveBetaResidue
import Conjectures.CenterManuscripts.FujiiCriticalExponent.Assembly

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Sources: EffectiveDisplacedLine, EffectiveMangoldt
-/

noncomputable section
open Complex Set MeasureTheory Filter
namespace Fujii.EffectiveMangoldt

private def band (l r c : ℝ) := (Icc l r).indicator (fun _ ↦ c)
private def tailWeight (t : ℝ) := 4050 * (t ^ (-2 : ℝ) + 10 * t ^ (-3 : ℝ))
private def tailBand := (Ioi (45 : ℝ)).indicator tailWeight
private def majorant (t : ℝ) : ℝ := band 0 1 28 t + band 1 5 (44/3) t +
  band 5 15 4 t + band 15 45 (20/9) t + tailBand t

private lemma band_nonneg (l r : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ band l r c x :=
  Set.indicator_nonneg (fun _ _ ↦ hc) _

private lemma tailBand_nonneg (x : ℝ) : 0 ≤ tailBand x := by
  apply Set.indicator_nonneg _ x
  intro t ht
  have : 0 ≤ t := le_trans (by norm_num) (le_of_lt (show 45 < t from ht))
  unfold tailWeight; positivity

private lemma majorant_nonneg (x : ℝ) : 0 ≤ majorant x := by
  unfold majorant
  linarith only [band_nonneg 0 1 (by norm_num : (0:ℝ)≤28) x,
    band_nonneg 1 5 (by norm_num : (0:ℝ)≤44/3) x, band_nonneg 5 15 (by norm_num : (0:ℝ)≤4) x,
    band_nonneg 15 45 (by norm_num : (0:ℝ)≤20/9) x, tailBand_nonneg x]

private lemma band_integrable (l r c : ℝ) : Integrable (band l r c) :=
  (integrableOn_const (s := Icc l r) (C := c) measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

private lemma tail_integrable : IntegrableOn tailWeight (Ioi (45:ℝ)) :=
  ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (by norm_num : (0:ℝ)<45)).add
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) (by norm_num : (0:ℝ)<45)).const_mul 10)).const_mul 4050

private lemma tailBand_integrable : Integrable tailBand := tail_integrable.integrable_indicator measurableSet_Ioi

private lemma majorant_integrable : Integrable majorant :=
  ((((band_integrable 0 1 28).add (band_integrable 1 5 (44/3))).add (band_integrable 5 15 4)).add
    (band_integrable 15 45 (20/9))).add tailBand_integrable

private lemma band_mass (l r c : ℝ) : ∫ x, band l r c x = max (r-l) 0 * c := by
  rw [band, integral_indicator_const c measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul]

private lemma tail_mass : ∫ x, tailBand x = 100 := by
  rw [tailBand, integral_indicator measurableSet_Ioi]
  simp only [tailWeight, integral_const_mul]
  rw [integral_add (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) (by norm_num : (0:ℝ)<45))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) (by norm_num : (0:ℝ)<45)).const_mul 10),
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) (by norm_num : (0:ℝ)<45),
    integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) (by norm_num : (0:ℝ)<45)]
  norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 45)]

private lemma majorant_mass : ∫ x, majorant x = 880/3 := by
  let h₁ := band_integrable 0 1 28
  let h₂ := band_integrable 1 5 (44/3)
  let h₃ := band_integrable 5 15 4
  let h₄ := band_integrable 15 45 (20/9)
  change (∫ x, (band 0 1 28 + band 1 5 (44/3) + band 5 15 4 + band 15 45 (20/9) + tailBand) x) = _
  rw [integral_add' (((h₁.add h₂).add h₃).add h₄) tailBand_integrable, integral_add' ((h₁.add h₂).add h₃) h₄,
    integral_add' (h₁.add h₂) h₃, integral_add' h₁ h₂]
  norm_num [band_mass, tail_mass]

private lemma majorant_abs_integrable : Integrable fun x : ℝ ↦ majorant |x| := by
  have hp : IntegrableOn (fun x : ℝ ↦ majorant |x|) (Ioi 0) :=
    majorant_integrable.integrableOn.congr_fun (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hn : IntegrableOn (fun x : ℝ ↦ majorant |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hp
  simpa only [Iic_union_Ioi, integrableOn_univ] using hn.union hp

private lemma height_bound {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hhalf : (1/2) * m ≤ 4/3) (hlin : x*m ≤ 4/3) (hcub : x^3*m ≤ 4050) :
    (10+x)*m ≤ majorant x := by
  have b₁ := band_nonneg 0 1 (by norm_num : (0:ℝ)≤28) x
  have b₂ := band_nonneg 1 5 (by norm_num : (0:ℝ)≤44/3) x
  have b₃ := band_nonneg 5 15 (by norm_num : (0:ℝ)≤4) x
  have b₄ := band_nonneg 15 45 (by norm_num : (0:ℝ)≤20/9) x
  have b₅ := tailBand_nonneg x
  unfold majorant
  by_cases h₁ : x ≤ 1
  · rw [band, indicator_of_mem (show x ∈ Icc 0 1 from ⟨hx,h₁⟩)]
    linarith only [hhalf,hlin,b₂,b₃,b₄,b₅]
  by_cases h₂ : x ≤ 5
  · have e : band 1 5 (44/3) x = 44/3 := indicator_of_mem (show x ∈ Icc 1 5 from ⟨(lt_of_not_ge h₁).le,h₂⟩) _
    rw [e]; linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h₁) hm,hlin,b₁,b₃,b₄,b₅]
  by_cases h₃ : x ≤ 15
  · have e : band 5 15 4 x = 4 := indicator_of_mem (show x ∈ Icc 5 15 from ⟨(lt_of_not_ge h₂).le,h₃⟩) _
    rw [e]; linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h₂) hm,hlin,b₁,b₂,b₄,b₅]
  by_cases h₄ : x ≤ 45
  · have e : band 15 45 (20/9) x = 20/9 := indicator_of_mem (show x ∈ Icc 15 45 from ⟨(lt_of_not_ge h₃).le,h₄⟩) _
    rw [e]; linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h₃) hm,hlin,b₁,b₂,b₃,b₅]
  · have hxp : 0 < x := lt_trans (by norm_num) (lt_of_not_ge h₄)
    have hmd : m ≤ 4050/x^3 := (le_div_iff₀ (pow_pos hxp 3)).mpr (by simpa only [mul_comm] using hcub)
    have e : tailBand x = tailWeight x := indicator_of_mem (show x ∈ Ioi 45 from lt_of_not_ge h₄) _
    have ht : (10+x)*m ≤ tailWeight x := by
      calc _ ≤ (10+x)*(4050/x^3) := mul_le_mul_of_nonneg_left hmd (by linarith)
           _ = _ := by unfold tailWeight; rw [Real.rpow_neg hx,Real.rpow_neg hx]; norm_num; field_simp; ring
    rw [e]; linarith only [ht,b₁,b₂,b₃,b₄]

private lemma norm_on_line {a u : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hu : u ∈ Icc (0:ℝ) 2) (y t : ℝ) :
    ‖continuedIntegrand a u y (vertical (-u-1/2) t)‖ ≤ majorant |t| * Real.exp ((-u-1/2)*y) := by
  let s := vertical (-u-1/2) t
  let m := ‖continuedSymbol a s‖
  obtain ⟨hg, hg'⟩ := continuedSymbol_line_bounds ha ha' hu t
  have hbound := height_bound (abs_nonneg t) (norm_nonneg (continuedSymbol a s))
    ((mul_le_mul_of_nonneg_right (le_max_left _ |t|) (norm_nonneg _)).trans hg)
    ((mul_le_mul_of_nonneg_right (le_max_right (1/2) _) (norm_nonneg _)).trans hg) hg'
  have hβ := beta_logDeriv_neg_half_le (z := s+u) (by simp [s]; ring)
  simp only [s, Complex.add_im, Complex.ofReal_im, add_zero, vertical_im] at hβ
  simp only [continuedIntegrand, norm_mul, norm_neg, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, vertical_re]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hβ (norm_nonneg _)).trans hbound) (Real.exp_pos _).le

private lemma continuous_on_line {a u : ℝ} (ha : 10 ≤ a) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    Continuous fun t ↦ continuedIntegrand a u y (vertical (-u-1/2) t) := by
  let s := vertical (-u-1/2)
  have hsc : Continuous s := by unfold s vertical; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  have ha₀ : 0 < a := by linarith
  have hn : chi4.LFunction (s t+u) ≠ 0 := beta_nonzero_neg_half (by simp [s]; ring)
  have hβ : ContinuousAt (logDeriv chi4.LFunction) (s t+u) :=
    ((analyticAt_beta (s t+u)).deriv.div (analyticAt_beta (s t+u)) hn).continuousAt
  have hs : s t ≠ 0 := fun h ↦ by have hh := congrArg Complex.re h; simp [s] at hh; linarith [hu.1]
  have hz : 0 < (1+s t/(a:ℂ)).re := by
    simp only [Complex.add_re,Complex.one_re,Complex.div_ofReal_re,s,vertical_re]
    have := (lt_div_iff₀ ha₀).mpr (by linarith [hu.2] : -1*a < -u-1/2)
    linarith
  have hcβ : ContinuousAt (fun v ↦ logDeriv chi4.LFunction (s v+u)) t :=
    hβ.comp (f := fun v ↦ s v+u) (hsc.continuousAt.add continuousAt_const)
  have hcΓ : ContinuousAt (fun v ↦ Complex.Gamma (1+s v/(a:ℂ))) t :=
    (Complex.hasDerivAt_Gamma_of_re_pos hz).continuousAt.comp
      (f := fun v ↦ 1+s v/(a:ℂ)) (continuousAt_const.add (hsc.continuousAt.div_const _))
  exact (hcβ.neg.mul (hcΓ.div hsc.continuousAt hs)).mul ((hsc.continuousAt.mul_const (y:ℂ)).cexp)

theorem displacedLine_integrable {a u : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    Integrable fun t : ℝ ↦ continuedIntegrand a u y (vertical (-u-1/2) t) :=
  (majorant_abs_integrable.mul_const (Real.exp ((-u-1/2)*y))).mono'
    (continuous_on_line ha hu y).aestronglyMeasurable (.of_forall (norm_on_line ha ha' hu y))

theorem displacedLine_norm_le {a u : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hu : u ∈ Icc (0:ℝ) 2) (y : ℝ) :
    ‖VerticalIntegral' (continuedIntegrand a u y) (-u-1/2)‖ ≤ 100 * Real.exp ((-u-1/2)*y) := by
  let w := Real.exp ((-u-1/2)*y)
  have hI := integral_mono ((displacedLine_integrable ha ha' hu y).norm) (majorant_abs_integrable.mul_const w)
    (norm_on_line ha ha' hu y)
  have hhalf : ∫ t in Ioi (0:ℝ), majorant t ≤ 880/3 :=
    (setIntegral_le_integral majorant_integrable (.of_forall majorant_nonneg)).trans_eq majorant_mass
  rw [verticalIntegral_normalized, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/(2*Real.pi))]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hI) (by positivity)).trans ?_
  rw [integral_mul_const,integral_comp_abs]
  change 1/(2*Real.pi) * ((2 * _) * w) ≤ 100 * w
  have hratio : (1/(2*Real.pi)) * (2*(∫ t in Ioi (0:ℝ), majorant t)) ≤ 100 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]; linarith only [hhalf, Real.pi_gt_three]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le

theorem continuousOn_displacedLine {a y : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hy : 0 ≤ y) :
    ContinuousOn (fun u : ℝ ↦ VerticalIntegral' (continuedIntegrand a u y) (-u-1/2)) (Icc 0 2) := by
  simp only [verticalIntegral_normalized]
  refine ContinuousOn.const_smul (g := fun u : ℝ ↦ ∫ t : ℝ, continuedIntegrand a u y (vertical (-u-1/2) t)) ?_ (1 / (2 * Real.pi) : ℝ)
  apply continuousOn_of_dominated (bound := fun t : ℝ ↦ majorant |t|)
  · intro u hu; exact (continuous_on_line ha hu y).aestronglyMeasurable
  · intro u hu; apply Eventually.of_forall; intro t
    apply (norm_on_line ha ha' hu y t).trans
    apply mul_le_of_le_one_right (majorant_nonneg _)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) hy)
  · exact majorant_abs_integrable
  · apply Eventually.of_forall; intro t
    let s (u : ℝ) := vertical (-u-1/2) t
    have hs : Continuous s := by unfold s vertical; fun_prop
    have he (u : ℝ) : s u + u = vertical (-1/2) t := by dsimp only [s]; rw [vertical_add_real]; congr 1; ring
    change ContinuousOn (fun u ↦ -logDeriv chi4.LFunction (s u+u) *
      (Complex.Gamma (1+s u/(a:ℂ))/s u) * Complex.exp (s u*y)) _
    simp only [he]
    intro u hu
    have hn : s u ≠ 0 := fun h ↦ by have hh := congrArg Complex.re h; simp [s] at hh; linarith [hu.1]
    have hp : 0 < (1 + s u/(a:ℂ)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re, s, vertical_re]
      have := (lt_div_iff₀ (by linarith : 0 < a)).mpr (by linarith [hu.2] : -1*a < -u-1/2)
      linarith
    have hG := (Complex.hasDerivAt_Gamma_of_re_pos hp).continuousAt.comp (f := fun v : ℝ ↦ 1+s v/(a:ℂ))
      (continuousAt_const.add (hs.continuousAt.div_const _))
    exact ((continuousAt_const.mul (hG.div hs.continuousAt hn)).mul
      ((hs.continuousAt.mul_const (y:ℂ)).cexp)).continuousWithinAt

theorem displacedLine_intervalIntegrable {a y : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hy : 0 ≤ y) :
    IntervalIntegrable (fun u : ℝ ↦ VerticalIntegral' (continuedIntegrand a u y) (-u-1/2)) volume 0 2 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
  exact continuousOn_displacedLine ha ha' hy

theorem integrated_displacedLine_norm_le {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) (hX : 1 < X) :
    ‖∫ u in (0:ℝ)..2, VerticalIntegral' (continuedIntegrand a u (Real.log X)) (-u-1/2)‖ ≤
      100 / (Real.sqrt X * Real.log X) := by
  let y := Real.log X
  have hy : 0 < y := Real.log_pos hX
  have hs : Real.exp (-y/2) = 1/Real.sqrt X := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (zero_lt_one.trans hX), one_div, ← Real.exp_neg]
    congr 1; dsimp [y]; ring
  let c := 100 * Real.exp (-y/2)
  let w (u : ℝ) := c * Real.exp (-y*u)
  have hw : IntegrableOn w (Ioi 0) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hy) 0).const_mul c
  have hsub : Ioc (0:ℝ) 2 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤2)]
  apply (norm_integral_le_integral_norm _).trans
  calc _ ≤ ∫ u in Ioc (0:ℝ) 2, w u := by
         apply integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hw.mono_set hsub)
         filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=2))] with u hu
         apply (displacedLine_norm_le ha ha' ⟨hu.1.le,hu.2⟩ y).trans_eq
         dsimp only [w,c]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
       _ ≤ ∫ u in Ioi (0:ℝ), w u := setIntegral_mono_set hw (.of_forall fun _ ↦ by dsimp [w,c]; positivity) (.of_forall fun _ hx ↦ hsub hx)
       _ = _ := by
         simp only [w, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hy), mul_zero, Real.exp_zero, neg_div_neg_eq]
         dsimp only [c]; rw [hs]; dsimp only [y]; ring

end Fujii.EffectiveMangoldt

end

noncomputable section
open MeasureTheory Set
namespace Fujii.EffectiveMangoldt
open CubeBounds

def centralWithoutZero (a y : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..2, startingLine a y u).re -
    ∫ u in (0:ℝ)..2, -(logDeriv chi4.LFunction (u:ℂ)).re

theorem mangoldt_sub_centralWithoutZero_lt {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    (∑' n : ℕ, mangoldtTerm a X n) - centralWithoutZero a (Real.log X) < -(13/126 : ℝ) := by
  let Z := ∫ u in (0:ℝ)..2, startingLine a (Real.log X) u
  have h := (Complex.re_le_norm (((∑' n, mangoldtTerm a X n : ℝ) : ℂ) - Z)).trans
    (mangoldt_sub_startingLine_norm_le ha hX)
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  unfold centralWithoutZero
  dsimp only [Z] at h
  linarith only [h, integral_neg_logDeriv_beta_lt]

theorem mangoldtUpperAt_of_centralWithoutZero {a X : ℝ} (ha : 0 < a) (hX : 0 < X)
    (h : centralWithoutZero a (Real.log X) ≤ Real.sqrt X / Real.log X *
      (max (EffectiveAssembly.oscillation a (Real.log X)) 0 + 0.44 / Real.log X) +
        100 / (Real.sqrt X * Real.log X) + 13/126) : EffectiveAssembly.MangoldtUpperAt a X := by
  unfold EffectiveAssembly.MangoldtUpperAt
  linarith only [h, mangoldt_sub_centralWithoutZero_lt ha hX]

end Fujii.EffectiveMangoldt

end
