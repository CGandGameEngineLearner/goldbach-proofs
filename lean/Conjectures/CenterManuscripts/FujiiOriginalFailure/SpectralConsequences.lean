import Conjectures.CenterManuscripts.FujiiOriginalFailure.FractionalFormula
import Conjectures.CenterManuscripts.FujiiOriginalFailure.PhaseRecurrence

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Filter Set
open scoped Topology
namespace Fujii


theorem spectralProfile_center_re (a r y : ℝ) :
    (spectralProfile a r (1/2) y).re = spectralRaceValue a r y := by
  norm_num [spectralProfile, spectralRaceValue]

private lemma leading_error_bound {q y C D : ℝ} {F F' : ℂ} (hy : 1 ≤ y) (hC : 0 ≤ C)
    (hderiv : ‖F'‖ ≤ D) (hformula : ‖(q : ℂ) - (F - F' / (y : ℂ))‖ ≤ C / y^2) :
    |q - F.re| ≤ (C + D) / y := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hreal := Complex.abs_re_le_norm ((q : ℂ) - F)
  rw [Complex.sub_re, Complex.ofReal_re] at hreal
  refine hreal.trans ((norm_sub_le_norm_sub_add_norm_sub (q : ℂ) (F - F' / y) F).trans ?_)
  rw [show F - F' / (y : ℂ) - F = -(F' / y) by abel, norm_neg, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hy₀.le, add_div]
  have hyy : y ≤ y^2 := by simpa [sq] using mul_le_mul_of_nonneg_left hy hy₀.le
  exact add_le_add (hformula.trans (div_le_div_of_nonneg_left hC hy₀ hyy))
    (div_le_div_of_nonneg_right hderiv hy₀.le)



theorem fractionalRace_leading_box (hRH : RH4) {a₀ a₁ r₀ r₁ : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) : ∃ K > 0, ∀ᶠ y : ℝ in atTop,
    ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁,
      |y * Real.exp (-y / 2) * fractionalRace a r (Real.exp y) - spectralRaceValue a r y| ≤ K / y := by
  obtain ⟨C, hC, hformula⟩ := fractionalFormula_uniform_box (a₁ := a₁) (r₁ := r₁) hRH ha₀ hr₀
  obtain ⟨A, hA, hM⟩ := mellinSymbol_iteratedDeriv_box (a₁ := a₁) (r₁ := r₁) ha₀ hr₀ 1
  obtain ⟨B, hB, hW⟩ := zeroWaveSigmaSeries_norm_le_box (a₁ := a₁) (r₁ := r₁) hRH ha₀ hr₀ 1
  have hc : (1/2 : ℝ) ∈ Ioo (5/16) (11/16) := by constructor <;> norm_num
  have hcc : (1/2 : ℝ) ∈ Icc (5/16) (11/16) := ⟨hc.1.le, hc.2.le⟩
  refine ⟨C + (A/2 + B), by linarith, ?_⟩
  filter_upwards [hformula, eventually_ge_atTop (1 : ℝ)] with y hform hy
  intro a ha r hr
  have hM' : ‖deriv (mellinSymbol a r) ((1/2 : ℝ) : ℂ)‖ ≤ A := by
    simpa [vertical, iteratedDeriv_succ] using hM a ha r hr _ hcc 0
  have hW' : ‖deriv (fun σ : ℝ ↦ zeroWave a r σ y) (1/2)‖ ≤ B := by
    rw [(hasDerivAt_zeroWave_sigma hRH (ha₀.trans_le ha.1) (hr₀.trans_le hr.1) hc y).deriv]
    exact hW a ha r hr _ hcc y
  have hD : ‖deriv (fun σ : ℝ ↦ spectralProfile a r σ y) (1/2)‖ ≤ A/2 + B := by
    rw [spectralProfile_deriv_sigma hRH (ha₀.trans_le ha.1) (hr₀.trans_le hr.1) hc]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hW')
    rw [norm_div, norm_neg, Complex.norm_two]
    exact div_le_div_of_nonneg_right hM' (by norm_num)
  rw [← spectralProfile_center_re]
  apply leading_error_bound hy hC.le hD
  simpa only [Complex.ofReal_mul] using hform a ha r hr


theorem fractionalRace_leadingLimit (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    FractionalRaceLeadingLimit a r := by
  obtain ⟨K, _, hK⟩ := fractionalRace_leading_box (a₁ := a) (r₁ := r) hRH ha hr
  unfold FractionalRaceLeadingLimit
  apply squeeze_zero_norm' _ (show Tendsto (fun y : ℝ ↦ K / y) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [hK] with y h
  simpa only [Real.norm_eq_abs] using h a ⟨le_rfl, le_rfl⟩ r ⟨le_rfl, le_rfl⟩


theorem fractionalRace_unbounded_above (hRH : RH4) {a r y₀ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hpos : 0 < spectralRaceValue a r y₀) (X₀ B : ℝ) : ∃ X > X₀, B < fractionalRace a r X :=
  fractionalRace_unbounded_above_of_spectral_pos hRH ha hr (fractionalRace_leadingLimit hRH ha hr)
    hpos X₀ B


theorem fractionalRace_unbounded_below (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (X₀ B : ℝ) : ∃ X > X₀, fractionalRace a r X < B :=
  fractionalRace_unbounded_below_of_leadingLimit hRH ha hr (fractionalRace_leadingLimit hRH ha hr) X₀ B


theorem fractionalRace_unbounded_both_of_sup_pos (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hsup : 0 < sSup (range (spectralRaceValue a r))) (X₀ B : ℝ) :
    (∃ X > X₀, B < fractionalRace a r X) ∧ (∃ X > X₀, fractionalRace a r X < -B) :=
  fractionalRace_unbounded_both_of_spectral_sup_pos hRH ha hr (fractionalRace_leadingLimit hRH ha hr)
    hsup X₀ B


theorem spectralRaceValue_bddAbove (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    BddAbove (range (spectralRaceValue a r)) := by
  obtain ⟨B, _, hB⟩ := zeroWaveSigmaSeries_norm_le_box (a₁ := a) (r₁ := r) hRH ha hr 0
  have hc : (1/2 : ℝ) ∈ Ioo (5/16) (11/16) := by constructor <;> norm_num
  refine ⟨(-mellinSymbol a r (1/2) / 2).re + B, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hW : ‖zeroWave a r (1/2) y‖ ≤ B := by
    have hw := iteratedDeriv_zeroWave_sigma_eq_tsum hRH ha hr hc 0 y
    rw [iteratedDeriv_zero] at hw
    rw [hw]
    exact hB a ⟨le_rfl, le_rfl⟩ r ⟨le_rfl, le_rfl⟩ _ ⟨hc.1.le, hc.2.le⟩ y
  rw [spectralRaceValue, Complex.sub_re]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hW)).1]

private lemma race_atBot_of_uniform_margin {S F : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hneg : ∀ y, F y ≤ -δ)
    (hlim : Tendsto (fun y : ℝ ↦ y * Real.exp (-y/2) * S (Real.exp y) - F y) atTop (𝓝 0)) :
    Tendsto S atTop atBot := by
  have hscale : Tendsto (fun y : ℝ ↦ y * Real.exp (-y/2)) atTop (𝓝 0) := by
    apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).congr
    intro y
    rw [Real.rpow_one, show -(1/2 : ℝ) * y = -y/2 by ring]
  have htail : Tendsto (fun y : ℝ ↦ S (Real.exp y)) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    have herr := hlim.eventually_lt_const (show 0 < δ/2 by positivity)
    have hsmall := (hscale.mul_const b).eventually_const_lt (show -(δ/2) < 0 * b by linarith)
    filter_upwards [herr, hsmall, eventually_gt_atTop (0 : ℝ)] with y he hs hy
    change y * Real.exp (-y/2) * S (Real.exp y) - F y < δ/2 at he
    change -(δ/2) < y * Real.exp (-y/2) * b at hs
    apply le_of_lt
    apply (mul_lt_mul_iff_right₀ (mul_pos hy (Real.exp_pos (-y/2)))).mp
    linarith only [he, hs, hneg y]
  apply (htail.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  change S (Real.exp (Real.log X)) = S X
  rw [Real.exp_log hX]


theorem fractionalRace_tendsto_atBot_of_uniform_neg (hRH : RH4) {a r δ : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hδ : 0 < δ) (hneg : ∀ y, spectralRaceValue a r y ≤ -δ) :
    Tendsto (fractionalRace a r) atTop atBot :=
  race_atBot_of_uniform_margin hδ hneg (fractionalRace_leadingLimit hRH ha hr)


theorem fractionalRace_tendsto_atBot_of_sup_neg (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hsup : sSup (range (spectralRaceValue a r)) < 0) : Tendsto (fractionalRace a r) atTop atBot := by
  apply fractionalRace_tendsto_atBot_of_uniform_neg hRH ha hr (neg_pos.mpr hsup)
  intro y
  rw [neg_neg]
  exact le_csSup (spectralRaceValue_bddAbove hRH ha hr) (mem_range_self y)

end Fujii
