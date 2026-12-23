import Conjectures.CenterManuscripts.FujiiOriginalFailure.LevyMultiplier

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace Fujii


def levyTailDensity (a₁ r₁ a₂ r₂ c : ℝ) : ℝ → ℝ :=
  (Ioi 1).indicator (levyDensityDiff a₁ r₁ a₂ r₂ c)


def levyFrontDensity (a₁ r₁ a₂ r₂ c : ℝ) : ℝ → ℝ :=
  (Ioc 0 1).indicator (levyDensityDiff a₁ r₁ a₂ r₂ c)


def levyTruncFrontDensity (a₁ r₁ a₂ r₂ c ε : ℝ) : ℝ → ℝ :=
  (Ioc ε 1).indicator (levyDensityDiff a₁ r₁ a₂ r₂ c)


theorem indicator_levyDensityDiff_eq_front_add_tail (a₁ r₁ a₂ r₂ c : ℝ) :
    (Ioi (0 : ℝ)).indicator (levyDensityDiff a₁ r₁ a₂ r₂ c) =
      levyFrontDensity a₁ r₁ a₂ r₂ c + levyTailDensity a₁ r₁ a₂ r₂ c := by
  simpa only [levyFrontDensity, levyTailDensity, Pi.add_def,
    Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)] using
    indicator_union_of_disjoint (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := 1))
      (levyDensityDiff a₁ r₁ a₂ r₂ c)

theorem measurable_levyDensityDiff (a₁ r₁ a₂ r₂ c : ℝ) :
    Measurable (levyDensityDiff a₁ r₁ a₂ r₂ c) :=
  ((measurable_levyDensity a₂ c).const_mul r₂).sub ((measurable_levyDensity a₁ c).const_mul r₁)

theorem measurable_levyTailDensity (a₁ r₁ a₂ r₂ c : ℝ) :
    Measurable (levyTailDensity a₁ r₁ a₂ r₂ c) :=
  (measurable_levyDensityDiff a₁ r₁ a₂ r₂ c).indicator measurableSet_Ioi

theorem measurable_levyFrontDensity (a₁ r₁ a₂ r₂ c : ℝ) :
    Measurable (levyFrontDensity a₁ r₁ a₂ r₂ c) :=
  (measurable_levyDensityDiff a₁ r₁ a₂ r₂ c).indicator measurableSet_Ioc

theorem measurable_levyTruncFrontDensity (a₁ r₁ a₂ r₂ c ε : ℝ) :
    Measurable (levyTruncFrontDensity a₁ r₁ a₂ r₂ c ε) :=
  (measurable_levyDensityDiff a₁ r₁ a₂ r₂ c).indicator measurableSet_Ioc


theorem levyDensityDiff_pos_of_r_lt {a r₁ r₂ v : ℝ} (ha : 0 < a) (hr : r₁ < r₂)
    (hv : 0 < v) (c : ℝ) : 0 < levyDensityDiff a r₁ a r₂ c v :=
  sub_pos.mpr (mul_lt_mul_of_pos_right hr (levyDensity_pos ha hv c))


theorem levyDensity_lt_of_a_lt {a₁ a₂ v : ℝ} (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hv : 0 < v) (c : ℝ) : levyDensity a₁ c v < levyDensity a₂ c v := by
  have hgap : 0 < 1 - Real.exp (-a₂ * v) := sub_pos.mpr <|
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha₂) hv)
  have hden : 1 - Real.exp (-a₂ * v) < 1 - Real.exp (-a₁ * v) := sub_lt_sub_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg ha) hv)) 1
  exact div_lt_div_of_pos_left (Real.exp_pos _) (mul_pos hv hgap) (mul_lt_mul_of_pos_left hden hv)


theorem levyDensityDiff_pos_of_a_lt {a₁ a₂ r v : ℝ} (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hr : 0 < r) (hv : 0 < v) (c : ℝ) : 0 < levyDensityDiff a₁ r a₂ r c v :=
  sub_pos.mpr (mul_lt_mul_of_pos_left (levyDensity_lt_of_a_lt ha₂ ha hv c) hr)

section Nonnegative
variable {a₁ r₁ a₂ r₂ c ε : ℝ}

theorem levyTailDensity_nonneg (hD : ∀ v > 0, 0 ≤ levyDensityDiff a₁ r₁ a₂ r₂ c v) (v : ℝ) :
    0 ≤ levyTailDensity a₁ r₁ a₂ r₂ c v :=
  indicator_nonneg (s := Ioi (1 : ℝ)) (fun x hx => hD x (zero_lt_one.trans hx)) v

theorem levyFrontDensity_nonneg (hD : ∀ v > 0, 0 ≤ levyDensityDiff a₁ r₁ a₂ r₂ c v) (v : ℝ) :
    0 ≤ levyFrontDensity a₁ r₁ a₂ r₂ c v :=
  indicator_nonneg (s := Ioc (0 : ℝ) 1) (fun x hx => hD x hx.1) v

theorem levyTruncFrontDensity_nonneg (hε : 0 ≤ ε) (hD : ∀ v > 0, 0 ≤ levyDensityDiff a₁ r₁ a₂ r₂ c v)
    (v : ℝ) : 0 ≤ levyTruncFrontDensity a₁ r₁ a₂ r₂ c ε v :=
  indicator_nonneg (s := Ioc ε 1) (fun x hx => hD x (hε.trans_lt hx.1)) v

theorem levyTailDensity_pos (hD : ∀ v > 0, 0 < levyDensityDiff a₁ r₁ a₂ r₂ c v) {v : ℝ}
    (hv : 1 < v) : 0 < levyTailDensity a₁ r₁ a₂ r₂ c v := by
  rw [levyTailDensity, indicator_of_mem (mem_Ioi.mpr hv)]
  exact hD v (zero_lt_one.trans hv)

end Nonnegative


theorem integrableOn_levyDensityDiff_Ioi {a₁ a₂ c ε : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hc : 0 < c) (hε : 0 < ε) (r₁ r₂ : ℝ) : IntegrableOn (levyDensityDiff a₁ r₁ a₂ r₂ c) (Ioi ε) :=
  ((integrableOn_levyDensity_Ioi ha₂ hc hε).const_mul r₂).sub
    ((integrableOn_levyDensity_Ioi ha₁ hc hε).const_mul r₁)


theorem integrableOn_mul_levyDensityDiff_Ioi {a₁ a₂ c ε : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hc : 0 < c) (hε : 0 < ε) (r₁ r₂ : ℝ) :
    IntegrableOn (fun v => v * levyDensityDiff a₁ r₁ a₂ r₂ c v) (Ioi ε) := by
  have h := ((integrableOn_mul_levyDensity_Ioi ha₂ hc hε).const_mul r₂).sub
    ((integrableOn_mul_levyDensity_Ioi ha₁ hc hε).const_mul r₁)
  unfold IntegrableOn
  convert h using 1
  funext v
  simp only [levyDensityDiff, Pi.sub_apply]
  ring

private lemma integrable_mul_indicator {s : Set ℝ} {D : ℝ → ℝ} (hs : MeasurableSet s)
    (h : IntegrableOn (fun v => v * D v) s) : Integrable (fun v => v * s.indicator D v) := by
  convert h.integrable_indicator hs using 1
  funext v
  by_cases hv : v ∈ s <;> simp [hv]

theorem integrable_levyTailDensity {a₁ a₂ c : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    (r₁ r₂ : ℝ) : Integrable (levyTailDensity a₁ r₁ a₂ r₂ c) :=
  (integrableOn_levyDensityDiff_Ioi ha₁ ha₂ hc zero_lt_one r₁ r₂).integrable_indicator measurableSet_Ioi

theorem integrable_mul_levyTailDensity {a₁ a₂ c : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    (r₁ r₂ : ℝ) : Integrable (fun v => v * levyTailDensity a₁ r₁ a₂ r₂ c v) :=
  integrable_mul_indicator measurableSet_Ioi (integrableOn_mul_levyDensityDiff_Ioi ha₁ ha₂ hc zero_lt_one r₁ r₂)

theorem integrable_levyTruncFrontDensity {a₁ a₂ c ε : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hc : 0 < c) (hε : 0 < ε) (r₁ r₂ : ℝ) : Integrable (levyTruncFrontDensity a₁ r₁ a₂ r₂ c ε) :=
  ((integrableOn_levyDensityDiff_Ioi ha₁ ha₂ hc hε r₁ r₂).mono_set Ioc_subset_Ioi_self).integrable_indicator
    measurableSet_Ioc

theorem integrable_mul_levyTruncFrontDensity {a₁ a₂ c ε : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hc : 0 < c) (hε : 0 < ε) (r₁ r₂ : ℝ) : Integrable (fun v => v * levyTruncFrontDensity a₁ r₁ a₂ r₂ c ε v) :=
  integrable_mul_indicator measurableSet_Ioc
    ((integrableOn_mul_levyDensityDiff_Ioi ha₁ ha₂ hc hε r₁ r₂).mono_set Ioc_subset_Ioi_self)


theorem integral_levyTailDensity_pos {a₁ r₁ a₂ r₂ c : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    (hD : ∀ v > 0, 0 < levyDensityDiff a₁ r₁ a₂ r₂ c v) : 0 < ∫ v, levyTailDensity a₁ r₁ a₂ r₂ c v := by
  apply (integral_pos_iff_support_of_nonneg (levyTailDensity_nonneg fun v hv => (hD v hv).le)
    (integrable_levyTailDensity ha₁ ha₂ hc r₁ r₂)).2
  have hsub : Ioi (1 : ℝ) ⊆ Function.support (levyTailDensity a₁ r₁ a₂ r₂ c) :=
    fun _ hv => (levyTailDensity_pos hD hv).ne'
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono (μ := volume) hsub)

private lemma levyPhase_mul_indicator_eq (s : Set ℝ) (D : ℝ → ℝ) (γ : ℝ) :
    (fun v => levyPhase γ v * ((s.indicator D v : ℝ) : ℂ)) = s.indicator (fun v => levyPhase γ v * (D v : ℂ)) := by
  funext v
  by_cases hv : v ∈ s <;> simp [hv]


theorem integral_levyPhase_mul_indicator {s : Set ℝ} (hs : MeasurableSet s) (D : ℝ → ℝ) (γ : ℝ) :
    (∫ v, levyPhase γ v * ((s.indicator D v : ℝ) : ℂ)) = ∫ v in s, levyPhase γ v * (D v : ℂ) := by
  rw [levyPhase_mul_indicator_eq, integral_indicator hs]



theorem integrable_levyPhase_mul_indicator_densityDiff {s : Set ℝ} (hs : MeasurableSet s) (hs₀ : s ⊆ Ioi 0)
    {a₁ a₂ c : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (r₁ r₂ γ : ℝ) :
    Integrable (fun v => levyPhase γ v * ((s.indicator (levyDensityDiff a₁ r₁ a₂ r₂ c) v : ℝ) : ℂ)) := by
  rw [levyPhase_mul_indicator_eq]
  exact ((integrableOn_levyPhase_mul_densityDiff ha₁ ha₂ hc r₁ r₂ γ).mono_set hs₀).integrable_indicator hs


theorem integral_levyPhase_mul_densityDiff_eq_front_add_tail {a₁ a₂ c : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (r₁ r₂ γ : ℝ) :
    (∫ v in Ioi (0 : ℝ), levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ)) =
      (∫ v, levyPhase γ v * (levyFrontDensity a₁ r₁ a₂ r₂ c v : ℂ)) +
      (∫ v, levyPhase γ v * (levyTailDensity a₁ r₁ a₂ r₂ c v : ℂ)) := by
  have h := integrableOn_levyPhase_mul_densityDiff ha₁ ha₂ hc r₁ r₂ γ
  rw [levyFrontDensity, levyTailDensity, integral_levyPhase_mul_indicator measurableSet_Ioc,
    integral_levyPhase_mul_indicator measurableSet_Ioi]
  simpa only [Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)] using
    setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := 1)) measurableSet_Ioi
      (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi zero_le_one))


theorem integral_levyFrontDensity_sub_trunc_eq {a₁ a₂ c ε : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (r₁ r₂ γ : ℝ) :
    (∫ v, levyPhase γ v * (levyFrontDensity a₁ r₁ a₂ r₂ c v : ℂ)) -
      (∫ v, levyPhase γ v * (levyTruncFrontDensity a₁ r₁ a₂ r₂ c ε v : ℂ)) =
        ∫ v in Ioc (0 : ℝ) ε, levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ) := by
  have h := integrableOn_levyPhase_mul_densityDiff ha₁ ha₂ hc r₁ r₂ γ
  rw [levyFrontDensity, levyTruncFrontDensity, integral_levyPhase_mul_indicator measurableSet_Ioc,
    integral_levyPhase_mul_indicator measurableSet_Ioc, sub_eq_iff_eq_add]
  simpa only [Ioc_union_Ioc_eq_Ioc hε₀ hε₁] using
    setIntegral_union (Ioc_disjoint_Ioc_of_le (a := (0 : ℝ)) (d := 1) (le_refl ε)) measurableSet_Ioc
      (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hε₀)))


private lemma norm_levyPhase_mul_densityDiff_le {a₁ a₂ c v : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hc : 0 < c) (hv : 0 < v) (r₁ r₂ γ : ℝ) :
    ‖levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ)‖ ≤
      γ ^ 2 * (|r₂| * (2 / c + 1 / a₂) + |r₁| * (2 / c + 1 / a₁)) := by
  have h (a : ℝ) (ha : 0 < a) : ‖levyIntegrand a c γ v‖ ≤ γ ^ 2 * (2 / c + 1 / a) :=
    (norm_levyIntegrand_le ha hc γ hv).trans <| mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hc).le) hv.le))
  calc
    _ = ‖(r₂ : ℂ) * levyIntegrand a₂ c γ v - (r₁ : ℂ) * levyIntegrand a₁ c γ v‖ := by
      congr 1
      simp only [levyDensityDiff, levyIntegrand, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    _ ≤ ‖(r₂ : ℂ) * levyIntegrand a₂ c γ v‖ + ‖(r₁ : ℂ) * levyIntegrand a₁ c γ v‖ := norm_sub_le _ _
    _ ≤ |r₂| * (γ ^ 2 * (2 / c + 1 / a₂)) + |r₁| * (γ ^ 2 * (2 / c + 1 / a₁)) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (h a₂ ha₂) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (h a₁ ha₁) (abs_nonneg _))
    _ = _ := by ring


theorem integral_norm_levyPhase_mul_densityDiff_Ioc_le {a₁ a₂ c ε : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (hε : 0 ≤ ε) (r₁ r₂ γ : ℝ) :
    (∫ v in Ioc (0 : ℝ) ε, ‖levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ)‖) ≤
      γ ^ 2 * (|r₂| * (2 / c + 1 / a₂) + |r₁| * (2 / c + 1 / a₁)) * ε := by
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) ε)
    (f := fun v => ‖levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ)‖)
    (C := γ ^ 2 * (|r₂| * (2 / c + 1 / a₂) + |r₁| * (2 / c + 1 / a₁))) (by simp [Real.volume_Ioc])
    (fun v hv => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_levyPhase_mul_densityDiff_le ha₁ ha₂ hc hv.1 r₁ r₂ γ)
  simpa only [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    Real.volume_real_Ioc_of_le hε, sub_zero] using hb


theorem norm_integral_levyTruncFrontDensity_sub_front_le {a₁ a₂ c ε : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (r₁ r₂ γ : ℝ) :
    ‖(∫ v, levyPhase γ v * (levyTruncFrontDensity a₁ r₁ a₂ r₂ c ε v : ℂ)) -
      (∫ v, levyPhase γ v * (levyFrontDensity a₁ r₁ a₂ r₂ c v : ℂ))‖ ≤
        γ ^ 2 * (|r₂| * (2 / c + 1 / a₂) + |r₁| * (2 / c + 1 / a₁)) * ε := by
  rw [norm_sub_rev, integral_levyFrontDensity_sub_trunc_eq ha₁ ha₂ hc hε₀ hε₁ r₁ r₂ γ]
  exact (norm_integral_le_integral_norm _).trans
    (integral_norm_levyPhase_mul_densityDiff_Ioc_le ha₁ ha₂ hc hε₀ r₁ r₂ γ)


theorem tendsto_integral_levyTruncFrontDensity {a₁ a₂ c : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (r₁ r₂ γ : ℝ) :
    Tendsto (fun ε : ℝ => ∫ v, levyPhase γ v * (levyTruncFrontDensity a₁ r₁ a₂ r₂ c ε v : ℂ))
      (𝓝[>] 0) (𝓝 (∫ v, levyPhase γ v * (levyFrontDensity a₁ r₁ a₂ r₂ c v : ℂ))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (g := fun ε : ℝ => γ ^ 2 * (|r₂| * (2 / c + 1 / a₂) + |r₁| * (2 / c + 1 / a₁)) * ε)
    (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact norm_integral_levyTruncFrontDensity_sub_front_le ha₁ ha₂ hc hε.1.le hε.2.le r₁ r₂ γ
  · have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul (γ ^ 2 * (|r₂| * (2 / c + 1 / a₂) + |r₁| * (2 / c + 1 / a₁)))


theorem tendsto_integral_levyPhase_mul_densityDiff_Ioc {a₁ a₂ c : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c) (r₁ r₂ γ : ℝ) :
    Tendsto (fun ε : ℝ => ∫ v in Ioc ε 1, levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ))
      (𝓝[>] 0) (𝓝 (∫ v in Ioc (0 : ℝ) 1, levyPhase γ v * (levyDensityDiff a₁ r₁ a₂ r₂ c v : ℂ))) := by
  simpa only [levyTruncFrontDensity, levyFrontDensity, integral_levyPhase_mul_indicator measurableSet_Ioc] using
    tendsto_integral_levyTruncFrontDensity ha₁ ha₂ hc r₁ r₂ γ

end Fujii
