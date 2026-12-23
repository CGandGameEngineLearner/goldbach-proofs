import Conjectures.CenterManuscripts.FujiiOriginalFailure.HigherPowers
import Conjectures.CenterManuscripts.FujiiOriginalFailure.ZeroTaylor

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Filter Set MeasureTheory
namespace Fujii

private def translationWeight (u : ℝ) : ℝ := Real.exp (-Real.log 2 * u)

private lemma weight_integrable : IntegrableOn translationWeight (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (Real.log_pos (by norm_num))) 0

private lemma weight_eq (u : ℝ) : translationWeight u = (2 : ℝ) ^ (-u) := by
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)), translationWeight]; ring_nf

private lemma weight_lower {u : ℝ} (hu : u ≤ 2) : 1 ≤ 4 * translationWeight u := by
  rw [weight_eq]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) (neg_le_neg hu)
  have he : (2 : ℝ) ^ (-(2 : ℝ)) = 1/4 := by norm_num [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ))]
  rw [he] at h; linarith



private lemma far_line_le {a r σ u : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ)
    (hfar : 3/2 ≤ σ + u) (y : ℝ) :
    ‖VerticalIntegral' (shiftedIntegrand a r u y) σ‖ ≤
      (4 * betaFarRightConstant * lineMass a r σ * Real.exp (σ*y)) * translationWeight u := by
  let B := 4 * betaFarRightConstant * translationWeight u * Real.exp (σ*y)
  have hpow : (2:ℝ)^(-(σ+u-3/2)) ≤ 4 * translationWeight u := by
    rw [weight_eq, ← show (2:ℝ)^(2:ℝ) = 4 by norm_num, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ht (t : ℝ) : ‖shiftedIntegrand a r u y (vertical σ t)‖ ≤ B * ‖mellinSymbol a r (vertical σ t)‖ := by
    rw [norm_shiftedIntegrand]
    have hβ := (beta_logDeriv_farRight_decay hfar t).trans (mul_le_mul_of_nonneg_left hpow betaFarRightConstant_pos.le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ (norm_nonneg _)) (Real.exp_pos _).le).trans_eq (by dsimp [B]; ring)
  rw [verticalIntegral_normalized, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/(2*Real.pi))]
  have hI := integral_mono_of_nonneg (.of_forall fun t ↦ norm_nonneg (shiftedIntegrand a r u y (vertical σ t)))
    ((mellinSymbol_verticalIntegrable ha hr hσ).norm.const_mul B) (.of_forall ht)
  apply (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hI) (by positivity : 0 ≤ 1/(2*Real.pi))).trans_eq
  rw [integral_const_mul]; unfold lineMass B vertical; ring

private lemma startingLine_integrable {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    IntegrableOn (fun u ↦ VerticalIntegral' (shiftedIntegrand a r u y) 2) (Ioi 0) := by
  have hm : Measurable fun u ↦ ∑' n, dampedMangoldtTerm a r y n u :=
    Measurable.tsum (fun n ↦ by unfold dampedMangoldtTerm; fun_prop)
  have he : (fun u ↦ ∑' n, dampedMangoldtTerm a r y n u) =ᵐ[volume.restrict (Ioi 0)]
      (fun u ↦ VerticalIntegral' (shiftedIntegrand a r u y) 2) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=0))] with u hu
    exact (dampedMangoldt_hasSum ha hr (le_of_lt hu) y).tsum_eq
  apply (weight_integrable.const_mul (4 * betaFarRightConstant * lineMass a r 2 * Real.exp (2*y))).mono' (hm.aestronglyMeasurable.congr he)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=0))] with u hu
  exact far_line_le ha hr (by norm_num) (by linarith [show 0 < u from hu]) y

private lemma near_lines_box (hRH : RH4) {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ {σ u : ℝ},
      σ ∈ Icc (1/4) 2 → 0 ≤ u → 1/16 ≤ |σ+u-1/2| → ∀ y : ℝ,
      ‖VerticalIntegral' (shiftedIntegrand a r u y) σ‖ ≤ D * Real.exp (σ*y) := by
  obtain ⟨B,hB,h⟩ := shiftedLine_majorant_box (a₁:=a₁) (r₁:=r₁) hRH ha₀ hr₀
  let g (t : ℝ) := (1+|t|)^(-(2:ℝ))
  have hg : Integrable g := by simpa only [g,Real.norm_eq_abs] using
    (integrable_one_add_norm (E:=ℝ) (r:=(2:ℝ)) (by norm_num))
  have hG : 0 ≤ ∫ t, g t := integral_nonneg fun t ↦ by dsimp [g]; positivity
  refine ⟨(1/(2*Real.pi)) * B * ∫ t, g t, by positivity, ?_⟩
  intro a ha r hr σ u hσ hu hgap y
  rw [verticalIntegral_normalized, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/(2*Real.pi))]
  have hI := integral_mono_of_nonneg (.of_forall fun t ↦ norm_nonneg (shiftedIntegrand a r u y (vertical σ t)))
    (hg.const_mul (B*Real.exp (σ*y))) (.of_forall (h a ha r hr hσ hu hgap y))
  apply (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hI) (by positivity : 0 ≤ 1/(2*Real.pi))).trans_eq
  rw [integral_const_mul]; ring

private def cutoffResidues (a r y : ℝ) : ℝ → ℂ :=
  (Ioc (0:ℝ) (1/8)).indicator (fun u ↦ ∑' ρ, shiftedResidue a r u y ρ)

private lemma cutoffResidues_integrable (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    Integrable (cutoffResidues a r y) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ zeroWave a r (1/2-u) y) (Icc 0 (1/8)) := by
    intro u hu
    have hs : 1/2-u ∈ Ioo (5/16:ℝ) (11/16) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ((hasDerivAt_zeroWave_sigma hRH ha hr hs y).continuousAt.comp
      (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  have hc : ContinuousOn (fun u : ℝ ↦ ∑' ρ, shiftedResidue a r u y ρ) (Icc 0 (1/8)) := by
    simp_rw [tsum_shiftedResidue_eq_wave hRH]
    exact ContinuousOn.mul (by fun_prop) hcont
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc

private lemma cutoffResidues_integral (a r y : ℝ) :
    ∫ u in Ioi 0, cutoffResidues a r y u = ∫ u in (0:ℝ)..(1/8), ∑' ρ, shiftedResidue a r u y ρ := by
  rw [cutoffResidues, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (show Ioc (0:ℝ) (1/8) ⊆ Ioi 0 from fun _ h ↦ h.1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/8)]




theorem integratedShift_uniform_box (hRH : RH4) {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ, 0 ≤ y →
      ‖(∫ u in Ioi 0, VerticalIntegral' (shiftedIntegrand a r u y) 2) -
        (∫ u in (0:ℝ)..(1/8), ∑' ρ, shiftedResidue a r u y ρ)‖ ≤ C * Real.exp (7/16*y) := by
  obtain ⟨D,hD,near⟩ := near_lines_box (a₁:=a₁) (r₁:=r₁) hRH ha₀ hr₀
  obtain ⟨A,hA,mass⟩ := lineMass_uniform_box (a₁:=a₁) (r₁:=r₁) ha₀ hr₀ (by norm_num : 0 < (7/16:ℝ))
  let K := 4*D + 4*betaFarRightConstant*A
  have hK : 0 ≤ K := by dsimp [K]; positivity [betaFarRightConstant_pos]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K/Real.log 2, by positivity, ?_⟩
  intro a ha r hr y hy
  have ha' := ha₀.trans_le ha.1
  have hr' := hr₀.trans_le hr.1
  have hn {σ u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2) (hσ : σ ∈ Icc (1/4:ℝ) 2) (hσ' : σ ≤ 7/16)
      (hg : 1/16 ≤ |σ+u-1/2|) : ‖VerticalIntegral' (shiftedIntegrand a r u y) σ‖ ≤
        (K * Real.exp (7/16*y)) * translationWeight u := by
    have h1 := (near a ha r hr hσ hu hg y).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ' hy)) hD)
    have h2 := le_mul_of_one_le_right (mul_nonneg hD (Real.exp_pos (7/16*y)).le) (weight_lower hu')
    apply (h1.trans h2).trans
    rw [show D * Real.exp (7/16*y) * (4 * translationWeight u) = 4*D * Real.exp (7/16*y) * translationWeight u by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 4*D ≤ K from le_add_of_nonneg_right (by positivity [betaFarRightConstant_pos])) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hbound (u : ℝ) (hu : 0 < u) :
      ‖VerticalIntegral' (shiftedIntegrand a r u y) 2 - cutoffResidues a r y u‖ ≤
        (K * Real.exp (7/16*y)) * translationWeight u := by
    by_cases hl : u ≤ 1/8
    · rw [cutoffResidues, indicator_of_mem (show u ∈ Ioc 0 (1/8) from ⟨hu,hl⟩),
        tsum_shiftedResidue_eq_wave hRH, ← infinite_shift_crossing hRH ha' hr' hu.le hl y, sub_sub_cancel]
      exact hn hu.le (by linarith) ⟨le_rfl,by norm_num⟩ (by norm_num)
        (by linarith only [neg_le_abs (1/4+u-1/2),hl])
    · rw [cutoffResidues, indicator_of_notMem (show u ∉ Ioc 0 (1/8) from fun hu' ↦ hl hu'.2), sub_zero,
        infinite_shift_no_crossing hRH ha' hr' (le_of_not_ge hl) y]
      by_cases hm : u ≤ 2
      · exact hn hu.le hm ⟨by norm_num,by norm_num⟩ le_rfl
          (by linarith only [le_abs_self (7/16+u-1/2),lt_of_not_ge hl])
      · apply (far_line_le ha' hr' (by norm_num : 0 < (7/16:ℝ)) (by linarith) y).trans
        have hw : 0 ≤ translationWeight u := (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_right _ hw
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left (mass a ha r hr) (by positivity [betaFarRightConstant_pos])).trans
          (le_add_of_nonneg_left (by positivity))
  rw [← cutoffResidues_integral, ← integral_sub (startingLine_integrable ha' hr' y) (cutoffResidues_integrable hRH ha' hr' y).integrableOn]
  apply (norm_integral_le_integral_norm _).trans
  have hI := integral_mono_of_nonneg (μ:=volume.restrict (Ioi 0)) (.of_forall fun u ↦ norm_nonneg (VerticalIntegral' (shiftedIntegrand a r u y) 2 - cutoffResidues a r y u))
    (weight_integrable.const_mul (K * Real.exp (7/16*y))) ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hbound))
  apply hI.trans_eq
  rw [integral_const_mul]
  unfold translationWeight
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hlog), mul_zero, Real.exp_zero]
  ring

end Fujii
