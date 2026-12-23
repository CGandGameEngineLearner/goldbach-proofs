import Conjectures.CenterManuscripts.FujiiOriginalFailure.ContourBounds
import Conjectures.CenterManuscripts.FujiiOriginalFailure.FarRight

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Filter MeasureTheory Set Complex
open scoped Topology Interval
namespace Fujii

private theorem logDeriv_on_contour (D : ℝ) (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {σ t η : ℝ}, 1/4 ≤ σ → 0 < η → 1/η ≤ D*(1+|t|) →
      (∀ ρ : StripZero, η ≤ ‖vertical σ t-ρ.val‖) →
        ‖logDeriv chi4.LFunction (vertical σ t)‖ ≤ C*(1+|t|)^2 := by
  obtain ⟨C,hC,h⟩ := beta_logDeriv_polyBound D hD
  refine ⟨max C betaFarRightConstant,hC.trans (le_max_left _ _),fun {σ t η} hlo hη hgap hsep ↦ ?_⟩
  by_cases hhi : σ ≤ 11/4
  · exact (h ⟨hlo,hhi⟩ hη hgap hsep).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine (beta_logDeriv_farRight_le (by linarith : 3/2 ≤ σ) t).trans ?_
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (hC.trans (le_max_left _ _)) (one_le_pow₀ (by linarith [abs_nonneg t])))

private def decayWeight (t : ℝ) := (1+|t|)^(-(2:ℝ))
private theorem decayWeight_eq (t : ℝ) : decayWeight t = 1/(1+|t|)^2 := by
  unfold decayWeight
  rw [Real.rpow_neg (by positivity),Real.rpow_two,one_div]
private theorem decayWeight_integrable : Integrable decayWeight := by
  change Integrable (fun t : ℝ ↦ (1+|t|)^(-(2:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (r := (2:ℝ)) (by norm_num))

private theorem norm_on_contour {a r u y σ t C B : ℝ}
    (hβ : ‖logDeriv chi4.LFunction (vertical (σ+u) t)‖ ≤ C*(1+|t|)^2)
    (hM : ‖mellinSymbol a r (vertical σ t)‖ ≤ B/(1+|t|)^4) :
    ‖shiftedIntegrand a r u y (vertical σ t)‖ ≤ C*B*Real.exp (σ*y)*decayWeight t := by
  rw [norm_shiftedIntegrand,decayWeight_eq]
  have hh := mul_le_mul hβ hM (norm_nonneg _) ((norm_nonneg _).trans hβ)
  apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
  field_simp [show 1+|t| ≠ 0 by positivity] <;> ring



theorem shiftedLine_majorant_box (hRH : RH4) {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Set.Icc a₀ a₁, ∀ r ∈ Set.Icc r₀ r₁, ∀ {σ u : ℝ},
      σ ∈ Set.Icc (1/4) 2 → 0 ≤ u → 1/16 ≤ |σ+u-1/2| → ∀ y t : ℝ,
      ‖shiftedIntegrand a r u y (vertical σ t)‖ ≤ B*Real.exp (σ*y)*(1+|t|)^(-(2:ℝ)) := by
  obtain ⟨C,hC,hβ⟩ := logDeriv_on_contour 16 (by norm_num)
  obtain ⟨B,hB,hM⟩ := mellinSymbol_polyBound_box (a₁:=a₁) (r₁:=r₁) (b:=2) ha₀ hr₀ (by norm_num : 0 < (1/4:ℝ)) 4
  refine ⟨C*B,mul_nonneg hC hB,fun a ha r hr {σ u} hσ hu hd y t ↦ ?_⟩
  apply norm_on_contour (hβ (by linarith [hσ.1]) (by norm_num : 0 < (1/16:ℝ)) (by linarith [abs_nonneg t]) ?_) (hM a ha r hr σ hσ t)
  intro ρ
  exact hd.trans (by simpa only [Complex.sub_re,vertical_re,re_stripZero hRH] using Complex.abs_re_le_norm (vertical (σ+u) t-ρ.val))


theorem shiftedLine_integrable (hRH : RH4) {a r σ u : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hσ : σ ∈ Set.Icc (1/4) 2) (hu : 0 ≤ u) (hd : 1/16 ≤ |σ+u-1/2|) (y : ℝ) :
    Integrable (fun t ↦ shiftedIntegrand a r u y (vertical σ t)) := by
  obtain ⟨B,_,hB⟩ := shiftedLine_majorant_box (a₁:=a) (r₁:=r) hRH ha hr
  have hσp := (show (0:ℝ)<1/4 by norm_num).trans_le hσ.1
  have hhalf : σ+u ≠ 1/2 := by intro h; rw [h,sub_self,abs_zero] at hd; norm_num at hd
  exact (decayWeight_integrable.const_mul (B*Real.exp (σ*y))).mono'
    (shiftedIntegrand_continuous_line hRH ha r y hσp (by linarith) hhalf).aestronglyMeasurable
    (.of_forall (hB a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ hσ hu hd y))

private def gap (T : ℝ) := 1/(4*betaLogCountConstant*Real.log (2+|T|))
private theorem gap_pos (T : ℝ) : 0 < gap T := by
  unfold gap; positivity [betaLogCountConstant_pos,Real.log_pos (show 1 < 2+|T| by linarith [abs_nonneg T])]
private theorem gap_inverse_le (T : ℝ) : 1/gap T ≤ (8*betaLogCountConstant)*(1+|T|) := by
  simp only [gap,one_div_one_div]
  have h := (Real.log_le_self (by positivity : 0 ≤ 2+|T|)).trans (show 2+|T| ≤ 2*(1+|T|) by linarith [abs_nonneg T])
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*betaLogCountConstant by positivity [betaLogCountConstant_pos])
  linarith only [h']


private theorem horizontal_vanish {a r u l : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : 0 ≤ u) (hl : l ∈ Set.Icc (1/4) 2) (y : ℝ) {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hpos : ∀ n, 0 ≤ T n)
    (hsep : ∀ n (t : ℝ), t = T n ∨ t = -T n → ∀ σ (ρ : StripZero), gap (T n) ≤ ‖vertical σ t-ρ.val‖) :
    Tendsto (fun n ↦ HIntegral (shiftedIntegrand a r u y) l 2 (T n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ HIntegral (shiftedIntegrand a r u y) l 2 (-T n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hβ⟩ := logDeriv_on_contour (8*betaLogCountConstant) (by positivity [betaLogCountConstant_pos])
  obtain ⟨B,hB,hM⟩ := mellinSymbol_polyBound_box (a₁:=a) (r₁:=r) (b:=2) ha hr (by norm_num : 0 < (1/4:ℝ)) 4
  let A := C*B*Real.exp (2*|y|)
  have HB (n : ℕ) (t : ℝ) (he : t = T n ∨ t = -T n) :
      ‖HIntegral (shiftedIntegrand a r u y) l 2 t‖ ≤ A*(1+T n)^(-(2:ℝ)) * |2-l| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    have hσ' : l ≤ σ ∧ σ ≤ 2 := by simpa only [uIcc_of_le hl.2,Set.mem_Icc] using uIoc_subset_uIcc hσ
    have habs : |t| = T n := he.elim (fun h ↦ by rw [h,abs_of_nonneg (hpos n)]) (fun h ↦ by rw [h,abs_neg,abs_of_nonneg (hpos n)])
    have hβ' := hβ (show 1/4 ≤ σ+u by linarith [hl.1,hσ'.1]) (gap_pos (T n))
      (show 1/gap (T n) ≤ _*(1+|t|) by simpa only [habs,abs_of_nonneg (hpos n)] using gap_inverse_le (T n)) (hsep n t he (σ+u))
    have hm := hM a ⟨le_rfl,le_rfl⟩ r ⟨le_rfl,le_rfl⟩ σ ⟨hl.1.trans hσ'.1,hσ'.2⟩ t
    have hn := norm_on_contour (y:=y) hβ' hm
    change ‖shiftedIntegrand a r u y (vertical σ t)‖ ≤ _
    apply hn.trans
    rw [decayWeight,habs]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith only [hpos n]) _)
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ C*B)
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self y) (by linarith [hl.1,hσ'.1])).trans
      (mul_le_mul_of_nonneg_right hσ'.2 (abs_nonneg y)))
  have hlim : Tendsto (fun n ↦ A*(1+T n)^(-(2:ℝ))*|2-l|) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : 0 < (2:ℝ))).comp (tendsto_atTop_add_const_left atTop 1 hT)
    simpa only [Function.comp_def,mul_zero,zero_mul] using (hh.const_mul A).mul_const |2-l|
  exact ⟨squeeze_zero_norm' (.of_forall fun n ↦ HB n _ (Or.inl rfl)) hlim,
    squeeze_zero_norm' (.of_forall fun n ↦ HB n _ (Or.inr rfl)) hlim⟩

set_option maxHeartbeats 1600000 in
private theorem limit_rectangle {f : ℂ → ℂ} {l b : ℝ} {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (htop : Tendsto (fun n ↦ HIntegral f l b (T n)) atTop (𝓝 0))
    (hbottom : Tendsto (fun n ↦ HIntegral f l b (-T n)) atTop (𝓝 0))
    (hl : Integrable (fun t ↦ f (vertical l t))) (hb : Integrable (fun t ↦ f (vertical b t))) :
    Tendsto (fun n ↦ RectangleIntegral' f (vertical l (-T n)) (vertical b (T n))) atTop
      (𝓝 (VerticalIntegral' f b - VerticalIntegral' f l)) := by
  have hneg : Tendsto (fun n ↦ -T n) atTop atBot := tendsto_neg_atTop_atBot.comp hT
  have hv₁ := (intervalIntegral_tendsto_integral hl hneg hT).const_smul I
  have hv₂ := (intervalIntegral_tendsto_integral hb hneg hT).const_smul I
  have h := (((hbottom.sub htop).add hv₂).sub hv₁).const_smul (1/(2*(Real.pi:ℂ)*I))
  simp only [RectangleIntegral', RectangleIntegral, vertical_re, vertical_im, VIntegral,
    VerticalIntegral', VerticalIntegral, smul_sub]
  simpa only [vertical, sub_self, zero_add, smul_sub] using h

private theorem exists_contour_heights (hRH : RH4) : ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
    (∀ n, 0 ≤ T n) ∧ (∀ n (t : ℝ), t = T n ∨ t = -T n → ∀ σ (ρ : StripZero), gap (T n) ≤ ‖vertical σ t-ρ.val‖) ∧
    (∀ n (ρ : StripZero), ρ.val.im ≠ T n ∧ ρ.val.im ≠ -T n) := by
  obtain ⟨T,_,hT,hs⟩ := exists_beta_avoiding_truncations hRH
  refine ⟨T,hT,fun n ↦ by linarith only [(hs n).1.1,Nat.cast_nonneg (α:=ℝ) n],?_,?_⟩
  · intro n t ht σ ρ
    simpa only [gap,Complex.ofReal_zero,sub_zero] using (hs n).2 (vertical σ t) (by simpa only [vertical_im] using ht) ρ 0
  · intro n ρ
    have hh (he : ρ.val.im = T n ∨ ρ.val.im = -T n) : False := by
      have h := (hs n).2 ρ.val he ρ 0
      have h' : gap (T n) ≤ 0 := by simpa only [Complex.ofReal_zero,sub_zero,sub_self,norm_zero,gap] using h
      exact (gap_pos _).not_ge h'
    exact ⟨fun h ↦ hh (Or.inl h),fun h ↦ hh (Or.inr h)⟩



theorem infinite_shift_crossing (hRH : RH4) {a r u : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : 0 ≤ u) (hu' : u ≤ 1/8) (y : ℝ) :
    VerticalIntegral' (shiftedIntegrand a r u y) 2 - VerticalIntegral' (shiftedIntegrand a r u y) (1/4) =
      -Complex.exp (((1/2-u : ℝ):ℂ)*y) * zeroWave a r (1/2-u) y := by
  obtain ⟨T,hT,hpos,hsep,havoid⟩ := exists_contour_heights hRH
  have hH := horizontal_vanish ha hr hu (show (1/4:ℝ) ∈ Set.Icc (1/4) 2 by constructor <;> norm_num) y hT hpos hsep
  have hl := shiftedLine_integrable hRH ha hr (show (1/4:ℝ) ∈ Set.Icc (1/4) 2 by constructor <;> norm_num) hu
    (show 1/16 ≤ |1/4+u-1/2| by linarith only [neg_le_abs (1/4+u-1/2),hu']) y
  have hb := shiftedLine_integrable hRH ha hr (show (2:ℝ) ∈ Set.Icc (1/4) 2 by constructor <;> norm_num) hu
    (show 1/16 ≤ |2+u-1/2| by linarith only [le_abs_self (2+u-1/2),hu]) y
  have hrct := limit_rectangle hT hH.1 hH.2 hl hb
  have hres := tendsto_shiftedResidues hRH ha hr (show u < 1/2 by linarith) y (tendsto_neg_atTop_atBot.comp hT) hT
  have he (n : ℕ) := rectangle_shift_crossing hRH ha r y hu hu' (show -(T n) ≤ T n by linarith [hpos n])
    (fun ρ ↦ (havoid n ρ).2) (fun ρ ↦ (havoid n ρ).1)
  simp_rw [he] at hrct
  exact (tendsto_nhds_unique hrct hres).trans (tsum_shiftedResidue_eq_wave hRH a r u y)


theorem infinite_shift_no_crossing (hRH : RH4) {a r u : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : 1/8 ≤ u) (y : ℝ) : VerticalIntegral' (shiftedIntegrand a r u y) 2 =
      VerticalIntegral' (shiftedIntegrand a r u y) (7/16) := by
  obtain ⟨T,hT,hpos,hsep,_⟩ := exists_contour_heights hRH
  have hu₀ : 0 ≤ u := by linarith
  have hσ : (7/16:ℝ) ∈ Set.Icc (1/4) 2 := by constructor <;> norm_num
  have hH := horizontal_vanish ha hr hu₀ hσ y hT hpos hsep
  have hl := shiftedLine_integrable hRH ha hr hσ hu₀
    (show 1/16 ≤ |7/16+u-1/2| by linarith only [le_abs_self (7/16+u-1/2),hu]) y
  have hb := shiftedLine_integrable hRH ha hr (show (2:ℝ) ∈ Set.Icc (1/4) 2 by constructor <;> norm_num) hu₀
    (show 1/16 ≤ |2+u-1/2| by linarith only [le_abs_self (2+u-1/2),hu₀]) y
  have hrct := limit_rectangle hT hH.1 hH.2 hl hb
  have he (n : ℕ) := rectangle_shift_no_crossing hRH ha r y hu (show -(T n) ≤ T n by linarith [hpos n])
  simp_rw [he] at hrct
  exact sub_eq_zero.mp (tendsto_nhds_unique hrct tendsto_const_nhds)

end Fujii
