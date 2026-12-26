import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U41
import Conjectures.Goldbach.RoughFifthMass
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger042 for the common LinnikFiveUnconditional environment.

/- AvenueRosser -/
section
/- Specialize the upper sieve endpoint to RoughFifthMass’s shared Suzuki library.
The Blue alias estimates use that version. -/

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.DimensionOneUpperFactor. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.DimensionOneUpperFactor (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section
namespace MathlibNt.SieveTheory.SwitchingPrinciple

noncomputable def jurkatRichertUpperLinearSieveFactor (s : ℝ) : ℝ :=
  if s ≤ 3 then
    2 * Real.exp Real.eulerMascheroniConstant / s
  else
    2 * Real.exp Real.eulerMascheroniConstant / s *
      (1 + jurkatRichertInnerIntegral s)

def DimensionOneUpperRosserDensityFundamentalLemma : Prop :=
  ∀ K ρ : ℝ, 1 < K → 0 < ρ →
    ∃ z₀ : ℝ, ∀ (S : BoundingSieve) (z Δ s : ℝ),
      z₀ ≤ z → 2 ≤ z → 0 < Δ →
      HasDimensionOneLocalProductBound S K →
      (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
      s = Real.log Δ / Real.log z →
      3 / 2 ≤ s → s ≤ 4 →
      S.mainSum
          (LinearSieve.upperRosserWeight S.prodPrimes (Nat.floor Δ + 1)) ≤
        (jurkatRichertUpperLinearSieveFactor s + ρ) *
          AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S

end MathlibNt.SieveTheory.SwitchingPrinciple
end

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiUpperSourcePairingWindowTail. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePairingWindowTail (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory

open Filter Topology MeasureTheory intervalIntegral Set
open scoped Interval

noncomputable section

theorem suzukiUpperSourcePairingWindowTail_of_sourceTail
    (hP : SuzukiUpperSourcePTail) :
    SuzukiUpperSourcePairingWindowTail := by
  unfold SuzukiUpperSourcePTail at hP
  have hp : SuzukiStandardUpperAdjointScaledTail :=
    suzukiStandardUpperAdjoint_scaledTail
  unfold SuzukiStandardUpperAdjointScaledTail at hp
  unfold SuzukiUpperSourcePairingWindowTail
  rw [Metric.tendsto_atTop] at hP hp ⊢
  intro ε hε
  obtain ⟨NP, hNP⟩ := hP 1 zero_lt_one
  obtain ⟨Np, hNp⟩ := hp 1 zero_lt_one
  refine ⟨max (max (NP + 1) Np) (max 2 (7 / ε)), ?_⟩
  intro s hs
  have hsNP : NP + 1 ≤ s :=
    le_trans (le_max_left (NP + 1) Np) (le_trans (le_max_left _ _) hs)
  have hsNp : Np ≤ s :=
    le_trans (le_max_right (NP + 1) Np) (le_trans (le_max_left _ _) hs)
  have hs2 : 2 ≤ s :=
    le_trans (le_max_left 2 (7 / ε)) (le_trans (le_max_right _ _) hs)
  have hspos : 0 < s := by linarith
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  apply lt_of_le_of_lt
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := 6 / s) ?_)
  · rw [show |s - (s - 1)| = 1 by
      rw [show s - (s - 1) = 1 by ring]
      norm_num, mul_one]
    have heps : 6 / s ≤ 6 / (7 / ε) := by
      gcongr
      exact le_trans (le_max_right 2 (7 / ε)) (le_trans (le_max_right _ _) hs)
    have hcalc : 6 / (7 / ε) < ε := by
      field_simp
      nlinarith
    exact heps.trans_lt hcalc
  · intro t ht
    rw [uIoc_of_le (by linarith : s - 1 ≤ s)] at ht
    have htS : s ≤ t + 1 := by linarith [ht.1]
    have htNP : NP ≤ t := by linarith [hsNP, ht.1]
    have htNp : Np ≤ t + 1 := hsNp.trans htS
    have hPb := hNP t htNP
    have hpb := hNp (t + 1) htNp
    rw [Real.dist_eq] at hPb hpb
    have hPnorm : ‖suzukiUpperSourceP t‖ ≤ 3 := by
      rw [Real.norm_eq_abs]
      have : |suzukiUpperSourceP t| < 3 := by
        rw [abs_sub_lt_iff] at hPb
        rw [abs_lt]
        constructor <;> linarith [hPb.1, hPb.2]
      exact this.le
    have hqnorm : ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ ≤ 2 := by
      rw [Real.norm_eq_abs]
      have : |(t + 1) * suzukiStandardUpperAdjoint (t + 1)| < 2 := by
        rw [abs_sub_lt_iff] at hpb
        rw [abs_lt]
        constructor <;> linarith [hpb.1, hpb.2]
      exact this.le
    have htpos : 0 < t + 1 := hspos.trans_le htS
    rw [show suzukiStandardUpperAdjoint (t + 1) =
        ((t + 1) * suzukiStandardUpperAdjoint (t + 1)) / (t + 1) by
          field_simp]
    rw [norm_mul, norm_div]
    simp only [Real.norm_eq_abs, abs_of_pos htpos]
    calc
      ‖(t + 1) * suzukiStandardUpperAdjoint (t + 1)‖ /
            (t + 1) * ‖suzukiUpperSourceP t‖
          ≤ 2 / (t + 1) * 3 := by gcongr
      _ ≤ 2 / s * 3 := by gcongr
      _ = 6 / s := by ring

end
end MathlibNt.SieveTheory
end

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiSecondIntervalJurkatRichertBridge. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiSecondIntervalJurkatRichertBridge (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open MeasureTheory intervalIntegral
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple

noncomputable section

noncomputable def suzukiLowerSecondIntervalSourceKernel (s : ℝ) : ℝ :=
  Real.log 3 +
    (∫ x in (4 : ℝ)..s, (x - 1)⁻¹) +
    ∫ x in (4 : ℝ)..s,
      SwitchingPrinciple.jurkatRichertInnerIntegral (x - 1) / (x - 1)

noncomputable def suzukiLowerSecondIntervalSourceFactor (A s : ℝ) : ℝ :=
  A / s * suzukiLowerSecondIntervalSourceKernel s

theorem suzukiLowerSecondIntervalSourceKernel_eq_jurkatRichert
    {s : ℝ} (hs : 4 ≤ s) :
    suzukiLowerSecondIntervalSourceKernel s =
      Real.log (s - 1) +
        ∫ u in (3 : ℝ)..s - 1,
          SwitchingPrinciple.jurkatRichertInnerIntegral u / u := by
  have hlog : (∫ x in (4 : ℝ)..s, (x - 1)⁻¹) =
      Real.log (s - 1) - Real.log 3 := by
    have hs1 : 0 < s - 1 := by linarith
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹) 1,
      show (4 : ℝ) - 1 = 3 by norm_num,
      integral_inv_of_pos (by norm_num : (0 : ℝ) < 3) hs1,
      Real.log_div hs1.ne' (by norm_num : (3 : ℝ) ≠ 0)]
  have hshift :
      (∫ x in (4 : ℝ)..s,
          SwitchingPrinciple.jurkatRichertInnerIntegral (x - 1) / (x - 1)) =
        ∫ u in (3 : ℝ)..s - 1,
          SwitchingPrinciple.jurkatRichertInnerIntegral u / u := by
    convert intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => SwitchingPrinciple.jurkatRichertInnerIntegral u / u)
      (a := (4 : ℝ)) (b := s) 1 using 1; norm_num
  unfold suzukiLowerSecondIntervalSourceKernel
  rw [hlog, hshift]
  ring

theorem suzukiLowerSecondIntervalNestedBracket_eq_sourceKernel
    {s : ℝ} (hs₄ : 4 ≤ s) (hs₆ : s ≤ 6) :
    Real.log 3 +
        (∫ x in (4 : ℝ)..s, (x - 1)⁻¹ *
          (1 + ∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t)) =
      suzukiLowerSecondIntervalSourceKernel s := by
  let J : ℝ → ℝ := fun y =>
    ∫ t in (2 : ℝ)..y, Real.log (t - 1) / t
  have hfcont : ContinuousOn (fun t : ℝ => Real.log (t - 1) / t)
      (Set.Icc (2 : ℝ) 4) := by
    apply (Real.continuousOn_log.comp
      (continuousOn_id.sub continuousOn_const) ?_).div continuousOn_id
    · intro t ht
      change t ≠ 0
      exact ne_of_gt (by linarith [ht.1] : 0 < t)
    · intro t ht
      change t - 1 ≠ 0
      exact ne_of_gt (by linarith [ht.1] : 0 < t - 1)
  have hfint : IntegrableOn (fun t : ℝ => Real.log (t - 1) / t)
      (Set.Icc (2 : ℝ) 4) volume :=
    hfcont.integrableOn_Icc
  have hJraw := intervalIntegral.continuousOn_primitive hfint
  have hJcont : ContinuousOn J (Set.Icc (2 : ℝ) 4) := by
    apply hJraw.congr
    intro y hy
    dsimp [J]
    exact intervalIntegral.integral_of_le hy.1
  have hshift : ContinuousOn (fun x : ℝ => J (x - 2))
      (Set.uIcc (4 : ℝ) s) := by
    apply hJcont.comp (continuousOn_id.sub continuousOn_const)
    intro x hx
    rw [Set.uIcc_of_le hs₄] at hx
    change x - 2 ∈ Set.Icc (2 : ℝ) 4
    exact ⟨by linarith [hx.1], by linarith [hx.2, hs₆]⟩
  have hinv : IntervalIntegrable (fun x : ℝ => (x - 1)⁻¹) volume 4 s := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_id.sub continuousOn_const).inv₀
    intro x hx
    rw [Set.uIcc_of_le hs₄] at hx
    exact ne_of_gt (by linarith [hx.1] : 0 < x - 1)
  have hdelayed : IntervalIntegrable
      (fun x : ℝ => SwitchingPrinciple.jurkatRichertInnerIntegral (x - 1) / (x - 1))
      volume 4 s := by
    have hcont : ContinuousOn (fun x : ℝ => J (x - 2) / (x - 1))
        (Set.uIcc (4 : ℝ) s) := by
      apply hshift.div (continuousOn_id.sub continuousOn_const)
      intro x hx
      rw [Set.uIcc_of_le hs₄] at hx
      simpa only [id_eq, Pi.sub_apply] using
        (ne_of_gt (by linarith [hx.1] : 0 < x - 1))
    apply ContinuousOn.intervalIntegrable
    apply hcont.congr
    intro x _hx
    unfold SwitchingPrinciple.jurkatRichertInnerIntegral
    dsimp [J]
    congr 2
    ring
  have hdecomp :
      (∫ x in (4 : ℝ)..s, (x - 1)⁻¹ *
          (1 + ∫ t in (2 : ℝ)..(x - 2), Real.log (t - 1) / t)) =
        (∫ x in (4 : ℝ)..s, (x - 1)⁻¹) +
          ∫ x in (4 : ℝ)..s,
            SwitchingPrinciple.jurkatRichertInnerIntegral (x - 1) / (x - 1) := by
    rw [← intervalIntegral.integral_add hinv hdelayed]
    apply intervalIntegral.integral_congr
    intro x _hx
    unfold SwitchingPrinciple.jurkatRichertInnerIntegral
    ring
  unfold suzukiLowerSecondIntervalSourceKernel
  rw [hdecomp]
  ring

theorem suzukiContinuousLowerFactor_eq_secondIntervalSourceFactor
    {H : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatLayers}
    (hH : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatSourceContract H)
    {s : ℝ} (hs₄ : 4 ≤ s) (hs₆ : s ≤ 6) :
    suzukiContinuousLowerFactor s =
      suzukiLowerSecondIntervalSourceFactor suzukiLowerSieveAmplitude s := by
  rw [suzukiContinuousLowerFactor_eq_second_source_formula hH hs₄ hs₆]
  unfold suzukiLowerSecondIntervalSourceFactor
  rw [suzukiLowerSecondIntervalNestedBracket_eq_sourceKernel hs₄ hs₆]

theorem suzukiLowerSecondIntervalSourceFactor_eq_dimensionOne_conditional
    {A s : ℝ}
    (hA : A = 2 * Real.exp Real.eulerMascheroniConstant)
    (hs : 4 ≤ s) :
    suzukiLowerSecondIntervalSourceFactor A s =
      SwitchingPrinciple.dimensionOneLowerLinearSieveFactor s := by
  rw [suzukiLowerSecondIntervalSourceFactor,
    suzukiLowerSecondIntervalSourceKernel_eq_jurkatRichert hs, hA]
  rfl

theorem suzukiContinuousLowerFactor_eq_dimensionOne_conditional
    {H : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatLayers}
    (hH : SwitchingPrinciple.SuzukiLemma144KappaOne.Section13HatSourceContract H)
    (hA : suzukiLowerSieveAmplitude =
      2 * Real.exp Real.eulerMascheroniConstant)
    {s : ℝ} (hs₄ : 4 ≤ s) (hs₆ : s ≤ 6) :
    suzukiContinuousLowerFactor s =
      SwitchingPrinciple.dimensionOneLowerLinearSieveFactor s := by
  rw [suzukiContinuousLowerFactor_eq_secondIntervalSourceFactor hH hs₄ hs₆]
  exact suzukiLowerSecondIntervalSourceFactor_eq_dimensionOne_conditional hA hs₄

end

end MathlibNt.SieveTheory
end

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiUpperSourcePTail. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePTail (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace MathlibNt.SieveTheory

open Filter Topology Set MeasureTheory intervalIntegral
open scoped Interval
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne

theorem tendsto_suzukiProposition118SourceQ_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceQ atTop (𝓝 0) := by
  obtain ⟨D, hD, hbound⟩ :=
    suzukiProposition118SourceQ_eventually_le_mul_exp hH
  apply squeeze_zero' (hbound.mono fun _ hs => hs.1)
    (hbound.mono fun _ hs => hs.2)
  simpa [mul_assoc] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul D

theorem tendsto_suzukiProposition118Source_parity_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto suzukiProposition118SourceTPlus atTop (𝓝 0) ∧
      Tendsto suzukiProposition118SourceTMinus atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ s : ℝ in atTop,
      0 ≤ suzukiProposition118SourceTPlus s ∧
        0 ≤ suzukiProposition118SourceTMinus s := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact ⟨tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith)),
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg hs k)⟩
  have hbound : ∀ᶠ s : ℝ in atTop,
      suzukiProposition118SourceTPlus s ≤ suzukiProposition118SourceQ s ∧
        suzukiProposition118SourceTMinus s ≤ suzukiProposition118SourceQ s := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hnonneg] with s hs hsign
    rw [suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr hs)]
    exact ⟨le_add_of_nonneg_right hsign.2, le_add_of_nonneg_left hsign.1⟩
  have hQ := tendsto_suzukiProposition118SourceQ_zero hH
  exact ⟨squeeze_zero' (hnonneg.mono fun _ hs => hs.1)
      (hbound.mono fun _ hs => hs.1) hQ,
    squeeze_zero' (hnonneg.mono fun _ hs => hs.2)
      (hbound.mono fun _ hs => hs.2) hQ⟩

private theorem suzukiUpperSourceP_eq_series
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourceP s =
      2 + suzukiProposition118SourceTPlus s -
        suzukiProposition118SourceTMinus s := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [suzukiUpperSourceP_of_le_two (by norm_num),
      suzukiProposition118SourceTMinus_at_two_eq_one hH]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (s := (2 : ℝ)) (by norm_num) (by norm_num)
    field_simp
    linarith
  · rw [suzukiUpperSourceP_of_two_lt hs, suzukiContinuousLowerTail]

private theorem suzukiUpperSourceParity_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y ∧
      IntervalIntegrable (fun t => suzukiProposition118SourceTMinus (t - 1)) volume x y := by
  have hQ := suzukiProposition118SourceQ_shift_intervalIntegrable hH
    (by linarith : 2 ≤ x) hxy
  have hlayer : ∀ n : ℕ, AEStronglyMeasurable
      (fun t => suzukiLayer 1 2 n (t - 1)) (volume.restrict (Set.uIoc x y)) := by
    intro n
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
    have hr := (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) n).continuous
    apply (hr.comp (continuousOn_id.sub continuousOn_const) ?_).congr
      (fun t _ => (KappaOneModel.layer_eq_suzukiLayer 2 n (t - 1)).symm)
    intro t ht
    unfold KappaOneModel.closedDomain KappaOneModel.eps
    simp only [Set.mem_Ici]
    rw [Set.mem_uIoc] at ht
    have heps : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num : 0 < 2)))
    dsimp
    rcases ht with ht | ht <;> linarith
  have hpmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTPlus (t - 1))
      (volume.restrict (Set.uIoc x y)) :=
    AEStronglyMeasurable.tsum (fun k => hlayer (2 * k + 1))
  have hmmeas : AEStronglyMeasurable
      (fun t => suzukiProposition118SourceTMinus (t - 1))
      (volume.restrict (Set.uIoc x y)) :=
    AEStronglyMeasurable.tsum (fun k => hlayer (2 * (k + 1)))
  constructor
  · apply hQ.mono_fun hpmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) :=
      tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) :=
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0,
      suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr ht2),
      abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith
  · apply hQ.mono_fun hmmeas
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.mem_uIoc] at ht
    have ht2 : 2 ≤ t - 1 := by rcases ht with ht | ht <;> linarith
    have hp0 : 0 ≤ suzukiProposition118SourceTPlus (t - 1) :=
      tsum_nonneg (suzukiLayer_one_two_odd_nonneg (by linarith))
    have hm0 : 0 ≤ suzukiProposition118SourceTMinus (t - 1) :=
      tsum_nonneg (fun k => suzukiLayer_one_two_even_nonneg ht2 k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hm0,
      suzukiProposition118SourceQ, ite_eq_right (not_lt.mpr ht2),
      abs_of_nonneg (add_nonneg hp0 hm0)]
    linarith

private theorem suzukiUpperSourceP_shift_intervalIntegrable_of_le_three
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    IntervalIntegrable (fun t => suzukiUpperSourceP (t - 1)) volume x y := by
  have hc : ContinuousOn
      (fun t : ℝ => suzukiLowerSieveAmplitude / (t - 1)) (Set.uIcc x y) := by
    apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
    intro t ht
    rw [uIcc_of_le hxy] at ht
    exact ne_of_gt (by linarith [hx, ht.1] : 0 < t - 1)
  apply hc.intervalIntegrable.congr
  intro t ht
  rw [uIoc_of_le hxy] at ht
  change suzukiLowerSieveAmplitude / (t - 1) = suzukiUpperSourceP (t - 1)
  rw [suzukiUpperSourceP_of_le_two (by linarith [ht.2, hy] : t - 1 ≤ 2)]

private theorem suzukiUpperSourceP_shift_intervalIntegrable
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => suzukiUpperSourceP (t - 1)) volume x y := by
  by_cases hy : y ≤ 3
  · exact suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hxy hy
  by_cases hx3 : 3 ≤ x
  · rcases suzukiUpperSourceParity_shift_intervalIntegrable hH hx3 hxy with ⟨hp, hm⟩
    have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume x y :=
      intervalIntegrable_const
    apply (hc.add hp).sub hm |>.congr
    intro t ht
    rw [uIoc_of_le hxy] at ht
    change 2 + suzukiProposition118SourceTPlus (t - 1) -
      suzukiProposition118SourceTMinus (t - 1) = suzukiUpperSourceP (t - 1)
    rw [suzukiUpperSourceP_eq_series hH (by linarith [hx3, ht.1] : 2 ≤ t - 1)]
  · have hx3' : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    exact (suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hx3' le_rfl).trans
      (by
        rcases suzukiUpperSourceParity_shift_intervalIntegrable hH le_rfl h3y with ⟨hp, hm⟩
        apply (intervalIntegrable_const.add hp).sub hm |>.congr
        intro t ht
        rw [uIoc_of_le h3y] at ht
        change 2 + suzukiProposition118SourceTPlus (t - 1) -
          suzukiProposition118SourceTMinus (t - 1) = suzukiUpperSourceP (t - 1)
        rw [suzukiUpperSourceP_eq_series hH (by linarith [ht.1] : 2 ≤ t - 1)])

private theorem suzukiUpperSourceP_weighted_sub_of_le_three
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 3) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  have hminus := suzukiProposition118SourceTMinus_weighted_sub hH hx hxy
  have hplusInt : IntervalIntegrable
      (fun t => suzukiProposition118SourceTPlus (t - 1)) volume x y := by
    have hc : ContinuousOn
        (fun t : ℝ => suzukiLowerSieveAmplitude / (t - 1) - 1) (Set.uIcc x y) := by
      apply (continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_).sub
        continuousOn_const
      intro t ht
      rw [uIcc_of_le hxy] at ht
      exact ne_of_gt (by linarith [hx, ht.1] : 0 < t - 1)
    apply hc.intervalIntegrable.congr_ae
    apply (ae_restrict_iff' measurableSet_uIoc).2
    have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne2] with t ht2
    intro ht
    rw [uIoc_of_le hxy] at ht
    have ht1 : 1 < t - 1 := lt_of_le_of_ne (by linarith [hx, ht.1] : 1 ≤ t - 1)
      (fun h => ht2 (by linarith))
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      ht1 (by linarith [ht.2, hy] : t - 1 ≤ 3)
    field_simp [ne_of_gt (by linarith : 0 < t - 1)] at hp ⊢
    linarith
  have hIntegral :
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
        (y - x) + ∫ t in x..y, suzukiProposition118SourceTPlus (t - 1) := by
    have hone : (∫ _t in x..y, (1 : ℝ)) = y - x := by simp
    rw [← hone, ← intervalIntegral.integral_add intervalIntegrable_const hplusInt]
    apply intervalIntegral.integral_congr_ae
    have hne2 : ∀ᵐ t : ℝ ∂volume, t ≠ 2 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := volume) (2 : ℝ))
    filter_upwards [hne2] with t ht2
    intro ht
    rw [uIoc_of_le hxy] at ht
    have ht1 : 1 < t - 1 := lt_of_le_of_ne (by linarith [hx, ht.1] : 1 ≤ t - 1)
      (fun h => ht2 (by linarith))
    rw [suzukiUpperSourceP_of_le_two (by linarith [ht.2, hy] : t - 1 ≤ 2)]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      ht1 (by linarith [ht.2, hy] : t - 1 ≤ 3)
    field_simp [ne_of_gt (by linarith : 0 < t - 1)] at hp ⊢
    linarith
  have hweighted (s : ℝ) (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
      s * suzukiUpperSourceP s =
        suzukiLowerSieveAmplitude + s -
          s * suzukiProposition118SourceTMinus s := by
    rw [suzukiUpperSourceP_eq_series hH hs2]
    have hp := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH
      (by linarith : 1 < s) hs3
    linarith
  rw [hweighted y (hx.trans hxy) hy, hweighted x hx (hxy.trans hy), hIntegral]
  linarith

private theorem suzukiUpperSourceP_weighted_sub_of_three_le
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  have hp := suzukiProposition118SourceTPlus_weighted_sub hH hx hxy
  have hm := suzukiProposition118SourceTMinus_weighted_sub hH (by linarith : 2 ≤ x) hxy
  rcases suzukiUpperSourceParity_shift_intervalIntegrable hH hx hxy with ⟨hpint, hmint⟩
  have hIntegral :
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
        2 * (y - x) +
          (∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) -
          ∫ t in x..y, suzukiProposition118SourceTMinus (t - 1) := by
    have htwo : (∫ _t in x..y, (2 : ℝ)) = 2 * (y - x) := by simp; ring
    calc
      (∫ t in x..y, suzukiUpperSourceP (t - 1)) =
          ∫ t in x..y, (2 + suzukiProposition118SourceTPlus (t - 1) -
            suzukiProposition118SourceTMinus (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hxy] at ht
        change suzukiUpperSourceP (t - 1) =
          2 + suzukiProposition118SourceTPlus (t - 1) -
            suzukiProposition118SourceTMinus (t - 1)
        rw [suzukiUpperSourceP_eq_series hH
          (by linarith [hx, ht.1] : 2 ≤ t - 1)]
      _ = (∫ _t in x..y, (2 : ℝ)) +
            (∫ t in x..y, suzukiProposition118SourceTPlus (t - 1)) -
            ∫ t in x..y, suzukiProposition118SourceTMinus (t - 1) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hpint) hmint,
          intervalIntegral.integral_add intervalIntegrable_const hpint]
      _ = _ := by rw [htwo]
  rw [suzukiUpperSourceP_eq_series hH (by linarith : 2 ≤ y),
    suzukiUpperSourceP_eq_series hH (by linarith : 2 ≤ x), hIntegral]
  linarith

theorem suzukiUpperSourceP_weighted_sub
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    y * suzukiUpperSourceP y - x * suzukiUpperSourceP x =
      ∫ t in x..y, suzukiUpperSourceP (t - 1) := by
  by_cases hy : y ≤ 3
  · exact suzukiUpperSourceP_weighted_sub_of_le_three hH hx hxy hy
  by_cases hx3 : 3 ≤ x
  · exact suzukiUpperSourceP_weighted_sub_of_three_le hH hx3 hxy
  · have hx3' : x ≤ 3 := le_of_not_ge hx3
    have h3y : 3 ≤ y := le_of_not_ge hy
    have hlo := suzukiUpperSourceP_weighted_sub_of_le_three hH hx hx3' le_rfl
    have hhi := suzukiUpperSourceP_weighted_sub_of_three_le hH le_rfl h3y
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (suzukiUpperSourceP_shift_intervalIntegrable_of_le_three hx hx3' le_rfl)
      (suzukiUpperSourceP_shift_intervalIntegrable hH (by norm_num) h3y)
    linarith

set_option maxHeartbeats 2000000 in
private theorem continuousOn_weighted_suzukiUpperSourceP
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {M : ℝ} (hM : 2 ≤ M) :
    ContinuousOn (fun s => s * suzukiUpperSourceP s) (Icc 2 M) := by
  let f : ℝ → ℝ := fun t => suzukiUpperSourceP (t - 1)
  have hf := suzukiUpperSourceP_shift_intervalIntegrable hH
    (x := (2 : ℝ)) (y := M) (by norm_num) hM
  have hprim := intervalIntegral.continuousOn_primitive
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hM).1 hf)
  have hc : ContinuousOn
      (fun s => 2 * suzukiUpperSourceP 2 + ∫ t in Ioc 2 s, f t)
      (Icc 2 M) := continuousOn_const.add hprim
  apply hc.congr
  intro s hs
  have hd := suzukiUpperSourceP_weighted_sub hH
    (x := (2 : ℝ)) (y := s) (by norm_num) hs.1
  rw [intervalIntegral.integral_of_le hs.1] at hd
  exact sub_eq_iff_eq_add'.mp hd

private theorem continuousOn_suzukiUpperSourceP
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ContinuousOn suzukiUpperSourceP (Ici (1 : ℝ)) := by
  intro s hs
  change 1 ≤ s at hs
  rcases lt_trichotomy s 2 with hs2 | rfl | hs2
  · have hr : ContinuousAt (fun u : ℝ => suzukiLowerSieveAmplitude / u) s :=
      continuousAt_const.div continuousAt_id (ne_of_gt (by linarith : 0 < s))
    apply hr.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [Filter.Eventually.filter_mono inf_le_left (Iio_mem_nhds hs2)] with u hu
      rw [suzukiUpperSourceP_of_le_two hu.le]
    · rw [suzukiUpperSourceP_of_le_two hs2.le]
  · have hr : ContinuousAt (fun u : ℝ => suzukiLowerSieveAmplitude / u) 2 :=
      continuousAt_const.div continuousAt_id (by norm_num)
    have hlo : ContinuousWithinAt suzukiUpperSourceP (Iic (2 : ℝ)) 2 := by
      apply hr.continuousWithinAt.congr
      · intro u hu
        exact suzukiUpperSourceP_of_le_two hu
      · exact suzukiUpperSourceP_of_le_two le_rfl
    have hW := continuousOn_weighted_suzukiUpperSourceP hH
      (M := (3 : ℝ)) (by norm_num)
    have hWsmall : ContinuousWithinAt
        (fun u => u * suzukiUpperSourceP u) (Icc (2 : ℝ) 3) 2 :=
      hW.continuousWithinAt ⟨le_rfl, by norm_num⟩
    have hsets : Icc (2 : ℝ) 3 =ᶠ[𝓝 (2 : ℝ)] Ici 2 := by
      filter_upwards [Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)] with u hu
      change (2 ≤ u ∧ u ≤ 3) ↔ 2 ≤ u
      exact ⟨fun h => h.1, fun h => ⟨h, hu.le⟩⟩
    have hWright : ContinuousWithinAt
        (fun u => u * suzukiUpperSourceP u) (Ici (2 : ℝ)) 2 :=
      hWsmall.congr_set hsets
    have hdiv := hWright.div continuousWithinAt_id (by norm_num : (2 : ℝ) ≠ 0)
    have hhi : ContinuousWithinAt suzukiUpperSourceP (Ici (2 : ℝ)) 2 := by
      apply hdiv.congr
      · intro u hu
        change 2 ≤ u at hu
        change suzukiUpperSourceP u = (u * suzukiUpperSourceP u) / u
        field_simp [ne_of_gt (by linarith : 0 < u)]
      · norm_num
    have hall := hlo.union hhi
    have hat : ContinuousAt suzukiUpperSourceP 2 := by
      simpa only [Iic_union_Ici, continuousWithinAt_univ] using hall
    exact hat.continuousWithinAt
  · have hW := continuousOn_weighted_suzukiUpperSourceP hH
      (M := s + 1) (by linarith)
    have hWat := hW.continuousAt (Icc_mem_nhds hs2 (by linarith : s < s + 1))
    have hdiv := hWat.div continuousAt_id (ne_of_gt (by linarith : 0 < s))
    apply hdiv.continuousWithinAt.congr
    · intro u hu
      change 1 ≤ u at hu
      change suzukiUpperSourceP u = (u * suzukiUpperSourceP u) / u
      field_simp [ne_of_gt (by linarith : 0 < u)]
    · change suzukiUpperSourceP s = (s * suzukiUpperSourceP s) / s
      field_simp [ne_of_gt (by linarith : 0 < s)]

theorem suzukiUpperSourceP_integralDDE_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePIntegralDDE :=
  ⟨continuousOn_suzukiUpperSourceP hH,
    fun _ _ hx hxy => suzukiUpperSourceP_weighted_sub hH hx hxy⟩

theorem suzukiUpperSourceP_tail_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePTail := by
  rcases tendsto_suzukiProposition118Source_parity_zero hH with ⟨hp, hm⟩
  unfold SuzukiUpperSourcePTail
  have htail : Tendsto (fun s : ℝ =>
      2 + suzukiProposition118SourceTPlus s -
        suzukiProposition118SourceTMinus s) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.add hp |>.sub hm
  apply htail.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with s hs
  rw [suzukiUpperSourceP_of_two_lt hs, suzukiContinuousLowerTail]

theorem suzukiUpperSourcePairingWindowTail_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SuzukiUpperSourcePairingWindowTail :=
  suzukiUpperSourcePairingWindowTail_of_sourceTail
    (suzukiUpperSourceP_tail_of_sourceContract hH)

theorem suzukiUpperSourcePairing_eq_two_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 2 ≤ s) :
    suzukiUpperSourcePairing suzukiStandardUpperAdjoint s = 2 := by
  apply suzukiUpperSourcePairing_eq_two
    (suzukiUpperSourceP_integralDDE_of_sourceContract hH)
  · intro u hu
    exact suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith)
  · exact suzukiUpperSourceP_tail_of_sourceContract hH
  · exact suzukiStandardUpperAdjoint_scaledTail
  · exact suzukiUpperSourcePairingWindowTail_of_sourceContract hH
  · exact hs

theorem suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    suzukiLowerSieveAmplitude =
      2 * Real.exp Real.eulerMascheroniConstant := by
  have hp : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt suzukiStandardUpperAdjoint
        (-suzukiStandardUpperAdjoint (t + 1) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    exact suzukiStandardUpperAdjoint_hasDerivAt_dde (by linarith [ht.1])
  have hpOn : ContinuousOn suzukiStandardUpperAdjoint (Ici (2 : ℝ)) := by
    intro t ht
    change 2 ≤ t at ht
    exact (suzukiStandardUpperAdjoint_hasDerivAt_dde
      (by linarith : 0 < t)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun t => suzukiStandardUpperAdjoint (t + 1) / t) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact hpOn.comp (continuousOn_id.add continuousOn_const) (by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        simp only [Set.mem_Ici]
        linarith [ht.1])
    · exact continuousOn_id
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      exact ne_of_gt (by linarith [ht.1] : 0 < t)
  exact suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_upperPairing
    hp hint (suzukiUpperSourcePairing_eq_two_of_sourceContract hH (by norm_num))
    suzukiStandardUpperAdjoint_one_eq_exp_neg_eulerMascheroni_unconditional

theorem suzukiContinuousLowerFactor_eq_dimensionOne_of_sourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs₄ : 4 ≤ s) (hs₆ : s ≤ 6) :
    suzukiContinuousLowerFactor s =
      SwitchingPrinciple.dimensionOneLowerLinearSieveFactor s :=
  suzukiContinuousLowerFactor_eq_dimensionOne_conditional hH
    (suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract hH)
    hs₄ hs₆

end MathlibNt.SieveTheory
end

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiUpperRosserDensityProducer. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserDensityProducer (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nous Research
-/

namespace MathlibNt.SieveTheory

open MeasureTheory intervalIntegral Set
open SuzukiFiniteContinuousLayers

noncomputable section

def SuzukiContinuousUpperFactorFirstIntervalIdentity : Prop :=
  ∀ s : ℝ, 3 / 2 ≤ s → s ≤ 3 →
    suzukiContinuousUpperFactor s = suzukiLowerSieveAmplitude / s

namespace SwitchingPrinciple

theorem suzukiContinuousUpperFactorFirstIntervalIdentity_of_sourceContract
    (H : SuzukiLemma144KappaOne.Section13HatLayers)
    (hH : SuzukiLemma144KappaOne.Section13HatSourceContract H) :
    SuzukiContinuousUpperFactorFirstIntervalIdentity := by
  intro s hslo hs3
  have hs1 : 1 < s := by linarith
  have hsource := mul_suzukiProposition118SourceTPlus_eq_amplitude_sub hH hs1 hs3
  unfold suzukiContinuousUpperFactor
  have hs0 : s ≠ 0 := ne_of_gt (by linarith)
  field_simp
  nlinarith

theorem suzukiContinuousUpperFactor_eq_jurkatRichertUpperLinearSieveFactor
    (H : SuzukiLemma144KappaOne.Section13HatLayers)
    (hH : SuzukiLemma144KappaOne.Section13HatSourceContract H)
    (hA : suzukiLowerSieveAmplitude =
      2 * Real.exp Real.eulerMascheroniConstant)
    {s : ℝ} (hslo : 3 / 2 ≤ s) (hshi : s ≤ 4) :
    suzukiContinuousUpperFactor s =
      jurkatRichertUpperLinearSieveFactor s := by
  by_cases hs3 : s ≤ 3
  · rw [suzukiContinuousUpperFactorFirstIntervalIdentity_of_sourceContract
      H hH s hslo hs3, hA]
    simp [jurkatRichertUpperLinearSieveFactor, hs3]
  · have h3s : 3 ≤ s := le_of_not_ge hs3
    have hsource :=
      suzukiContinuousUpperFactor_eq_second_source_formula
        hH h3s (hshi.trans (by norm_num : (4 : ℝ) ≤ 5))
    rw [hsource, hA]
    unfold jurkatRichertUpperLinearSieveFactor
    rw [ite_eq_right hs3]
    rfl

theorem suzukiContinuousUpperFactor_eq_jurkatRichertUpperLinearSieveFactor_of_sourceContract
    (H : SuzukiLemma144KappaOne.Section13HatLayers)
    (hH : SuzukiLemma144KappaOne.Section13HatSourceContract H)
    {s : ℝ} (hslo : 3 / 2 ≤ s) (hshi : s ≤ 4) :
    suzukiContinuousUpperFactor s =
      jurkatRichertUpperLinearSieveFactor s :=
  suzukiContinuousUpperFactor_eq_jurkatRichertUpperLinearSieveFactor H hH
    (suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract hH)
    hslo hshi

end SwitchingPrinciple
end

end MathlibNt.SieveTheory
end

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.UpperRosserSuzukiActualBridge. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.UpperRosserSuzukiActualBridge (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

noncomputable def upperSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) : ℝ :=
  ∑ q ∈ suzukiSupportedBelow S z,
    S.nu q * sourceDiscreteEuler S q *
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
        ((suzukiSupportedBelow S z).filter (fun p => q < p)) k

private theorem upper_ceilDiv_ceilDiv_eq
    {D a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (D ⌈/⌉ a) ⌈/⌉ b = D ⌈/⌉ (a * b) := by
  exact MathlibNt.SieveTheory.ceilDiv_ceilDiv_eq ha hb

private theorem upperSuzukiUnnormalizedLayer_succ
    (S : BoundingSieve) (D z k : ℕ) :
    upperSuzukiUnnormalizedLayer S D z (k + 1) =
      ∑ p₀ ∈ (suzukiSupportedBelow S z).filter (fun p => p ^ 3 < D),
        S.nu p₀ * ∑ p₁ ∈ suzukiSupportedBelow S p₀,
          S.nu p₁ * upperSuzukiUnnormalizedLayer S
            (D ⌈/⌉ (p₀ * p₁)) p₁ k := by
  classical
  let Z := suzukiSupportedBelow S z
  unfold upperSuzukiUnnormalizedLayer
  change (∑ q ∈ Z,
      S.nu q * sourceDiscreteEuler S q *
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (Z.filter (fun p => q < p)) (k + 1)) = _
  have hexpand (q : ℕ) (hq : q ∈ Z) :
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (Z.filter (fun p => q < p)) (k + 1) =
        ∑ p₀ ∈ Z.filter (fun p => q < p),
          ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
              (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            S.nu p₀ * S.nu p₁ *
              upperRosserBoundaryChainsFixedDepthDensity S.nu
                (D ⌈/⌉ (p₀ * p₁)) q
                ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k := by
    apply upperRosserBoundaryChainsFixedDepthDensity_succ S.nu
    · simp
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    · intro p hp
      exact Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.le
  have hrewrite :
      (∑ q ∈ Z,
        S.nu q * sourceDiscreteEuler S q *
          upperRosserBoundaryChainsFixedDepthDensity S.nu D q
            (Z.filter (fun p => q < p)) (k + 1)) =
      ∑ q ∈ Z,
        S.nu q * sourceDiscreteEuler S q *
          (∑ p₀ ∈ Z.filter (fun p => q < p),
            ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
                (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
              S.nu p₀ * S.nu p₁ *
                upperRosserBoundaryChainsFixedDepthDensity S.nu
                  (D ⌈/⌉ (p₀ * p₁)) q
                  ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hexpand q hq]
  rw [hrewrite]
  change (∑ q ∈ Z,
      S.nu q * sourceDiscreteEuler S q *
        (∑ p₀ ∈ Z.filter (fun p => q < p),
          ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
              (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            S.nu p₀ * S.nu p₁ *
              upperRosserBoundaryChainsFixedDepthDensity S.nu
                (D ⌈/⌉ (p₀ * p₁)) q
                ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k)) = _
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ p₀ ∈ Z,
          ∑ q ∈ Z.filter (fun q => q < p₀),
            ∑ p₁ ∈ (Z.filter (fun p => q < p)).filter
                (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
              S.nu q * sourceDiscreteEuler S q *
                (S.nu p₀ * S.nu p₁ *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
          apply Finset.sum_comm'
          intro q p₀
          simp only [Finset.mem_filter]
          tauto
    _ = ∑ p₀ ∈ Z,
          ∑ p₁ ∈ Z.filter (fun p₁ => p₁ < p₀ ∧ p₀ ^ 3 < D),
            ∑ q ∈ Z.filter (fun q => q < p₁),
              S.nu q * sourceDiscreteEuler S q *
                (S.nu p₀ * S.nu p₁ *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((Z.filter (fun p => q < p)).filter (fun p => p < p₁)) k) := by
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          apply Finset.sum_comm'
          intro q p₁
          constructor
          · intro h
            rcases h with ⟨hq, hp₁⟩
            have hq' := Finset.mem_filter.mp hq
            have hp₁' := Finset.mem_filter.mp hp₁
            have hp₁base := Finset.mem_filter.mp hp₁'.1
            exact ⟨Finset.mem_filter.mpr ⟨hq'.1, hp₁base.2⟩,
              Finset.mem_filter.mpr ⟨hp₁base.1, hp₁'.2⟩⟩
          · intro h
            rcases h with ⟨hq, hp₁⟩
            have hq' := Finset.mem_filter.mp hq
            have hp₁' := Finset.mem_filter.mp hp₁
            exact ⟨Finset.mem_filter.mpr ⟨hq'.1, hq'.2.trans hp₁'.2.1⟩,
              Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨hp₁'.1, hq'.2⟩, hp₁'.2⟩⟩
    _ = ∑ p₀ ∈ Z.filter (fun p => p ^ 3 < D),
          S.nu p₀ * ∑ p₁ ∈ suzukiSupportedBelow S p₀,
            S.nu p₁ *
              (∑ q ∈ suzukiSupportedBelow S p₁,
                S.nu q * sourceDiscreteEuler S q *
                  upperRosserBoundaryChainsFixedDepthDensity S.nu
                    (D ⌈/⌉ (p₀ * p₁)) q
                    ((suzukiSupportedBelow S p₁).filter (fun p => q < p)) k) := by
          rw [Finset.sum_filter]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          have hp₀z : p₀ < z := (Finset.mem_filter.mp hp₀).2
          by_cases hcut : p₀ ^ 3 < D
          · rw [ite_eq_left hcut]
            apply Finset.sum_congr
            · ext p₁
              simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hp₁S, hp₁z⟩, hp₁p₀, _⟩
                exact ⟨hp₁S, hp₁p₀⟩
              · rintro ⟨hp₁S, hp₁p₀⟩
                exact ⟨⟨hp₁S, hp₁p₀.trans hp₀z⟩,
                  hp₁p₀, hcut⟩
            · intro p₁ hp₁
              have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2
              have hp₁z : p₁ < z := hp₁p₀.trans hp₀z
              apply Finset.sum_congr
              · ext q
                simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
                constructor
                · rintro ⟨⟨hqS, hqz⟩, hqp₁⟩
                  exact ⟨hqS, hqp₁⟩
                · rintro ⟨hqS, hqp₁⟩
                  exact ⟨⟨hqS, hqp₁.trans hp₁z⟩,
                    hqp₁⟩
              · intro q hq
                have hcarrier :
                    (Z.filter (fun p => q < p)).filter (fun p => p < p₁) =
                      (suzukiSupportedBelow S p₁).filter (fun p => q < p) := by
                  ext p
                  simp only [Z, suzukiSupportedBelow, Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨⟨hpS, hpz⟩, hqp⟩, hpp₁⟩
                    exact ⟨⟨hpS, hpp₁⟩, hqp⟩
                  · rintro ⟨⟨hpS, hpp₁⟩, hqp⟩
                    exact ⟨⟨⟨hpS, hpp₁.trans hp₁z⟩, hqp⟩, hpp₁⟩
                rw [hcarrier]
                ring
          · rw [ite_eq_right hcut]
            apply Finset.sum_eq_zero
            intro p₁ hp₁
            exact False.elim (hcut (Finset.mem_filter.mp hp₁).2.2)
    _ = _ := by
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₀ hp₀
          apply Finset.sum_congr rfl
          intro p₁ hp₁
          rfl

theorem suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer
    (S : BoundingSieve) (D z k : ℕ) (hD : 1 < D) :
    suzukiSourceV S (2 * k + 1) D z =
      upperSuzukiUnnormalizedLayer S D z k := by
  induction k generalizing D z with
  | zero =>
      classical
      rw [show 2 * 0 + 1 = 1 by omega, suzukiSourceV_one]
      change (∑ q ∈ (suzukiSupportedBelow S z).filter (fun q => D ≤ q ^ 3),
          S.nu q * sourceDiscreteEuler S q) =
        ∑ q ∈ suzukiSupportedBelow S z,
          S.nu q * sourceDiscreteEuler S q *
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              ((suzukiSupportedBelow S z).filter (fun p => q < p)) 0
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      have hqprime : q.Prime :=
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [upperRosserBoundaryChainsFixedDepthDensity_zero S.nu hD
        (by simp) hqprime]
      · by_cases hcube : D ≤ q ^ 3 <;> simp [hcube]
      · intro p hp
        exact (Finset.mem_filter.mp hp).2.le
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
        suzukiSourceV_odd_succ_eq_upper_only S (by omega)
          (show Odd (2 * k + 3) from ⟨k + 1, by omega⟩)]
      rw [upperSuzukiUnnormalizedLayer_succ]
      apply Finset.sum_congr rfl
      intro p₀ hp₀
      apply congrArg (fun x : ℝ => S.nu p₀ * x)
      rw [suzukiSourceV_succ_eq_unrestricted S (by omega)
        (by
          intro hodd
          exact (Nat.not_odd_iff_even.mpr
            (show Even (2 * k + 2) from ⟨k + 1, by omega⟩) hodd).elim)]
      apply Finset.sum_congr rfl
      intro p₁ hp₁
      have hp₀pos : 0 < p₀ := (Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp₀).1).1).pos
      have hp₁prime : p₁.Prime := Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp hp₁).1
      have hDres : 1 < (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
        have hcut : p₀ ^ 3 < D := (Finset.mem_filter.mp hp₀).2
        have hp₁p₀ : p₁ < p₀ := (Finset.mem_filter.mp hp₁).2
        have hle : p₀ ≤ (D ⌈/⌉ p₀) ⌈/⌉ p₁ := by
          by_contra hn
          have hc : (D ⌈/⌉ p₀) ⌈/⌉ p₁ < p₀ := Nat.lt_of_not_ge hn
          have hmul₁ := (ceilDiv_le_iff_le_mul hp₁prime.pos).1 hc.le
          have hmul₀ := (ceilDiv_le_iff_le_mul hp₀pos).1 hmul₁
          have hp₁le : p₁ ≤ p₀ := hp₁p₀.le
          nlinarith [hp₁prime.two_le]
        exact hp₁prime.one_lt.trans_le (hp₁p₀.le.trans hle)
      rw [ih ((D ⌈/⌉ p₀) ⌈/⌉ p₁) p₁ hDres,
        upper_ceilDiv_ceilDiv_eq hp₀pos hp₁prime.pos]

theorem suzukiActualT_odd_eq_sum_upperSuzukiUnnormalizedLayers
    (S : BoundingSieve) (D z m : ℕ) (hD : 1 < D) :
    suzukiActualT S (2 * m + 1) D z =
      ∑ k ∈ Finset.range (m + 1), upperSuzukiUnnormalizedLayer S D z k := by
  induction m with
  | zero =>
      rw [show 2 * 0 + 1 = 1 by omega, suzukiActualT_one,
        suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer S D z 0 hD]
      simp
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
        suzukiActualT_add_two]
      have hlayer : suzukiSourceV S (2 * m + 1 + 2) D z =
          upperSuzukiUnnormalizedLayer S D z (m + 1) := by
        simpa only [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega] using
          suzukiSourceV_odd_eq_upperSuzukiUnnormalizedLayer S D z (m + 1) hD
      rw [hlayer, ih]
      simpa only [add_comm] using (Finset.sum_range_succ
        (fun k => upperSuzukiUnnormalizedLayer S D z k) (m + 1)).symm

end MathlibNt.SieveTheory
end

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.UpperRosserSuzukiExactBridge. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.UpperRosserSuzukiExactBridge (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple

def UpperRosserSuzukiExactBridge : Prop :=
  ∀ (S : BoundingSieve) (D z : ℕ),
    1 < D →
    (∀ p ∈ S.prodPrimes.primeFactors, p < D) →
    (∀ p ∈ S.prodPrimes.primeFactors, p < z) →
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        suzukiActualT S (2 * S.prodPrimes.primeFactors.card + 1) D z

private theorem upper_euler_factor_ne_zero
    (S : BoundingSieve) {p : ℕ} (hp : p ∈ S.prodPrimes.primeFactors) :
    1 - S.nu p ≠ 0 := by
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdiv : p ∣ S.prodPrimes :=
    (Nat.mem_primeFactors_of_ne_zero S.prodPrimes_ne_zero).mp hp |>.2
  exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv))

private theorem upper_euler_product_split_at
    (S : BoundingSieve) {q : ℕ} (hq : q ∈ S.prodPrimes.primeFactors) :
    (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) =
      sourceDiscreteEuler S q * (1 - S.nu q) *
        ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p => q < p),
          (1 - S.nu p) := by
  classical
  let P := S.prodPrimes.primeFactors
  let L := P.filter (fun p => p < q)
  let U := P.filter (fun p => q < p)
  have hrest : P.filter (fun p => ¬p < q) = insert q U := by
    ext p
    simp only [P, U, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hpP, hpq⟩
      by_cases hpqeq : p = q
      · exact Or.inl hpqeq
      · exact Or.inr ⟨hpP,
          Nat.lt_of_le_of_ne (Nat.le_of_not_gt hpq) (fun h => hpqeq h.symm)⟩
    · rintro (rfl | ⟨hpP, hqp⟩)
      · exact ⟨hq, by omega⟩
      · exact ⟨hpP, by omega⟩
  have hqU : q ∉ U := by simp [U]
  calc
    (∏ p ∈ P, (1 - S.nu p)) =
        (∏ p ∈ L, (1 - S.nu p)) *
          ∏ p ∈ P.filter (fun p => ¬p < q), (1 - S.nu p) :=
      (Finset.prod_filter_mul_prod_filter_not P (fun p => p < q)
        (fun p => 1 - S.nu p)).symm
    _ = (∏ p ∈ L, (1 - S.nu p)) *
          ((1 - S.nu q) * ∏ p ∈ U, (1 - S.nu p)) := by
      rw [hrest, Finset.prod_insert hqU]
    _ = sourceDiscreteEuler S q * (1 - S.nu q) *
          ∏ p ∈ P.filter (fun p => q < p), (1 - S.nu p) := by
      unfold sourceDiscreteEuler suzukiSupportedBelow
      ring

private theorem upper_relative_depth_mul_fullEuler
    (S : BoundingSieve) {D q k : ℕ}
    (hq : q ∈ S.prodPrimes.primeFactors) :
    (S.nu q / (1 - S.nu q)) *
        upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k *
        (∏ p ∈ S.prodPrimes.primeFactors, (1 - S.nu p)) =
      S.nu q * sourceDiscreteEuler S q *
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k := by
  have hqfactor : 1 - S.nu q ≠ 0 := upper_euler_factor_ne_zero S hq
  have htailfactor :
      (∏ p ∈ S.prodPrimes.primeFactors.filter (fun p => q < p),
        (1 - S.nu p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact upper_euler_factor_ne_zero S (Finset.mem_filter.mp hp).1
  unfold upperRosserBoundaryChainsFixedDepthRelativeDensity
  rw [upper_euler_product_split_at S hq]
  field_simp [hqfactor, htailfactor]

private theorem upper_boundary_depth_sum_extend_to_support
    (S : BoundingSieve) (D q : ℕ) :
    (∑ k ∈ Finset.range
        ((S.prodPrimes.primeFactors.filter (fun p => q < p)).card + 1),
      upperRosserBoundaryChainsFixedDepthDensity S.nu D q
        (S.prodPrimes.primeFactors.filter (fun p => q < p)) k) =
      ∑ k ∈ Finset.range (S.prodPrimes.primeFactors.card + 1),
        upperRosserBoundaryChainsFixedDepthDensity S.nu D q
          (S.prodPrimes.primeFactors.filter (fun p => q < p)) k := by
  apply Finset.sum_subset
  · apply Finset.range_mono
    exact Nat.add_le_add_right
      (Finset.card_le_card (Finset.filter_subset (fun p => q < p)
        S.prodPrimes.primeFactors)) 1
  · intro k hkBig hkSmall
    apply upperRosserBoundaryChainsFixedDepthDensity_eq_zero_of_card_lt
    simp only [Finset.mem_range] at hkBig hkSmall
    omega

theorem mainSum_upperRosserWeight_eq_sieveProduct_add_suzukiActualT
    (S : BoundingSieve) (D z : ℕ) (hD : 1 < D)
    (hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D)
    (hz : ∀ p ∈ S.prodPrimes.primeFactors, p < z) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        suzukiActualT S (2 * S.prodPrimes.primeFactors.card + 1) D z := by
  classical
  let P := S.prodPrimes.primeFactors
  let V := ∏ p ∈ P, (1 - S.nu p)
  have hprime : ∀ p ∈ P, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors hp
  have hfactor : ∀ p ∈ P, 1 - S.nu p ≠ 0 :=
    fun _ hp => upper_euler_factor_ne_zero S hp
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr hfactor
  have hratio :=
    LinearSieve.upperRosserSetDensityRatio_eq_one_add_sum_relativeBoundaryDepths
      S.nu P hD hprime hlevel hfactor
  have hterm (q : ℕ) (hq : q ∈ P) :
      (S.nu q / (1 - S.nu q) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
              (P.filter (fun p => q < p)) k) * V =
        S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k := by
    calc
      (S.nu q / (1 - S.nu q) *
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
              (P.filter (fun p => q < p)) k) * V =
          ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            (S.nu q / (1 - S.nu q)) *
              upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
                (P.filter (fun p => q < p)) k * V := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
            S.nu q * sourceDiscreteEuler S q *
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
            apply Finset.sum_congr rfl
            intro k hk
            exact upper_relative_depth_mul_fullEuler S hq
      _ = S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k := by
            rw [← Finset.mul_sum,
              upper_boundary_depth_sum_extend_to_support S D q]
  have hdensity :
      LinearSieve.upperRosserSetDensitySum S.nu D P =
        V + ∑ q ∈ P,
          S.nu q * sourceDiscreteEuler S q *
            ∑ k ∈ Finset.range (P.card + 1),
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
    calc
      LinearSieve.upperRosserSetDensitySum S.nu D P =
          (LinearSieve.upperRosserSetDensitySum S.nu D P / V) * V :=
        (div_mul_cancel₀ _ hV).symm
      _ = (1 + ∑ q ∈ P,
          (S.nu q / (1 - S.nu q)) *
            ∑ k ∈ Finset.range ((P.filter (fun p => q < p)).card + 1),
              upperRosserBoundaryChainsFixedDepthRelativeDensity S.nu D q
                (P.filter (fun p => q < p)) k) * V := by rw [hratio]
      _ = V + ∑ q ∈ P,
          S.nu q * sourceDiscreteEuler S q *
            ∑ k ∈ Finset.range (P.card + 1),
              upperRosserBoundaryChainsFixedDepthDensity S.nu D q
                (P.filter (fun p => q < p)) k := by
        rw [add_mul, one_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro q hq
        exact hterm q hq
  have hsupport : suzukiSupportedBelow S z = P := by
    ext p
    simp only [suzukiSupportedBelow, P, Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · exact fun hp => ⟨hp, hz p hp⟩
  have hboundary :
      (∑ q ∈ P,
        S.nu q * sourceDiscreteEuler S q *
          ∑ k ∈ Finset.range (P.card + 1),
            upperRosserBoundaryChainsFixedDepthDensity S.nu D q
              (P.filter (fun p => q < p)) k) =
        ∑ k ∈ Finset.range (P.card + 1),
          upperSuzukiUnnormalizedLayer S D z k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    unfold upperSuzukiUnnormalizedLayer
    rw [hsupport]
  rw [LinearSieve.mainSum_upperRosserWeight_eq_setDensitySum]
  change LinearSieve.upperRosserSetDensitySum S.nu D P = _
  rw [hdensity, hboundary,
    ← suzukiActualT_odd_eq_sum_upperSuzukiUnnormalizedLayers
      S D z P.card hD]
  simp [P, V, AnalyticNumberTheory.Sieve.sieveProductPrimeFactors]

theorem upperRosserSuzukiExactBridge : UpperRosserSuzukiExactBridge := by
  intro S D z hD hlevel hz
  exact (mainSum_upperRosserWeight_eq_sieveProduct_add_suzukiActualT
    S D z hD hlevel hz).le

end MathlibNt.SieveTheory
end

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiUpperRosserAllDepth. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserAllDepth (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open Set Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable section

theorem errorEnvelope_odd_le_sixteen_on_upper_window
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {N : ℕ} (hN : Odd N) {D d s : ℝ}
    (hd : 0 ≤ d) (hD : 1 < D) (hlog : 4 ^ d ≤ Real.log D)
    (hslo : 3 / 2 ≤ s) (hshi : s ≤ 4) :
    errorEnvelope H N D d s ≤ 16 := by
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hsd : s ^ d ≤ (4 : ℝ) ^ d :=
    Real.rpow_le_rpow hs0 (by linarith) hd
  have hlogpos : 0 < Real.log D := Real.log_pos hD
  have hratio : s ^ d / Real.log D ≤ 1 :=
    (div_le_one hlogpos).2 (hsd.trans hlog)
  have hbase0 : 0 ≤ 1 + s ^ d / Real.log D := by positivity
  have hperturb : (1 + s ^ d / Real.log D) ^ s ≤ 16 := by
    calc
      (1 + s ^ d / Real.log D) ^ s ≤ (2 : ℝ) ^ s :=
        Real.rpow_le_rpow hbase0 (by linarith) hs0
      _ ≤ (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hshi
      _ = 16 := by norm_num
  have hweighted_nonneg : 0 ≤ weightedHat H .plus s := by
    unfold weightedHat
    exact mul_nonneg (sq_nonneg s) (hH.positive .plus s (by linarith)).le
  have hweighted : weightedHat H .plus s ≤ 1 := by
    by_cases hs3 : s ≤ 3
    · rw [hH.initial_plus s (by linarith) (by norm_num; linarith)]
      norm_num
    · have h3s : 3 < s := lt_of_not_ge hs3
      have hanti : AntitoneOn (weightedHat H .plus) (Icc (3 : ℝ) s) :=
        weightedHat_antitoneOn_Icc_closed hH .plus (by norm_num [ErrorSign.epsilon])
      have hle := hanti ⟨le_rfl, h3s.le⟩ ⟨h3s.le, le_rfl⟩ h3s.le
      rw [hH.initial_plus 3 (by norm_num) (by norm_num)] at hle
      norm_num at hle ⊢
      exact hle
  have hT : 0 ≤ H.Tplus s := by
    exact (hH.positive .plus s (by linarith)).le
  have hsT : s * H.Tplus s ≤ 1 := by
    have hw : s ^ 2 * H.Tplus s ≤ 1 := by
      simpa [weightedHat, Section13HatLayers.T] using hweighted
    nlinarith
  rw [errorEnvelope_odd hN]
  calc
    (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s =
        (1 + s ^ d / Real.log D) ^ s * (s * H.Tplus s) := by ring
    _ ≤ 16 * 1 := mul_le_mul hperturb hsT (mul_nonneg hs0 hT) (by norm_num)
    _ = 16 := by norm_num

theorem eventually_all_odd_depth_suzuki_error_upper_window
    (H : Section13HatLayers) (hH : Section13HatContract H 2)
    {C K d Δ ρ : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hΔ : 0 < Δ)
    (hρ : 0 < ρ) :
    ∀ᶠ D : ℝ in atTop, ∀ N : ℕ, Odd N → ∀ s : ℝ,
      3 / 2 ≤ s → s ≤ 4 →
      0 ≤ C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) ∧
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) < ρ := by
  have hdecay : Tendsto (fun D : ℝ => (Real.log D) ^ (-Δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hΔ).comp Real.tendsto_log_atTop
  let A : ℝ := C * Real.exp (Real.sqrt K) * 16
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsmall : ∀ᶠ D : ℝ in atTop, A * (Real.log D) ^ (-Δ) < ρ := by
    have hmul : Tendsto (fun D : ℝ => A * (Real.log D) ^ (-Δ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => A) atTop (𝓝 A)).mul hdecay)
    exact (tendsto_order.1 hmul).2 ρ hρ
  have hlargeLog : ∀ᶠ D : ℝ in atTop, (4 : ℝ) ^ d ≤ Real.log D :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((4 : ℝ) ^ d))
  filter_upwards [hsmall, hlargeLog, eventually_gt_atTop (1 : ℝ)] with D hsmallD hlogD hD
  intro N hN s hslo hshi
  have hE := errorEnvelope_odd_le_sixteen_on_upper_window H hH hN hd hD hlogD hslo hshi
  have hE0 : 0 ≤ errorEnvelope H N D d s :=
    errorEnvelope_nonneg H N hD (by linarith)
      (hH.positive (ErrorSign.ofDepth N) s (by linarith)).le
  have hlog0 : 0 ≤ Real.log D := (Real.log_pos hD).le
  have hdecay0 : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlog0 _
  constructor
  · positivity
  · calc
      C * Real.exp (Real.sqrt K) * errorEnvelope H N D d s *
          (Real.log D) ^ (-Δ) ≤ A * (Real.log D) ^ (-Δ) := by
            apply mul_le_mul_of_nonneg_right _ hdecay0
            dsimp [A]
            exact mul_le_mul_of_nonneg_left hE
              (mul_nonneg hC (Real.exp_pos _).le)
      _ < ρ := hsmallD

theorem finiteSourceLayer_two_mul_add_one_eq_sum_oddLayers
    (m : ℕ) (s : ℝ) :
    finiteSourceLayer 1 2 (2 * m + 1) s =
      ∑ k ∈ Finset.range (m + 1), suzukiLayer 1 2 (2 * k + 1) s := by
  classical
  have hcarrier :
      (Finset.Icc 1 (2 * m + 1)).filter (fun n => n % 2 = 1) =
        (Finset.range (m + 1)).image (fun k => 2 * k + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnm⟩, hnOdd⟩
      refine ⟨n / 2, ?_, ?_⟩ <;> omega
    · rintro ⟨k, hk, rfl⟩
      constructor <;> omega
  unfold finiteSourceLayer
  rw [show (2 * m + 1) % 2 = 1 by omega]
  rw [← Finset.sum_filter, hcarrier, Finset.sum_image]
  intro a ha b hb hab
  change 2 * a + 1 = 2 * b + 1 at hab
  omega

theorem finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (m : ℕ) {s : ℝ} (hs : 1 < s) :
    finiteSourceLayer 1 2 (2 * m + 1) s ≤
      suzukiContinuousUpperFactor s - 1 := by
  rw [finiteSourceLayer_two_mul_add_one_eq_sum_oddLayers]
  unfold suzukiContinuousUpperFactor suzukiProposition118SourceTPlus
  have hsum := summable_suzukiProposition118SourceTPlus_of_sourceContract hH hs
  linarith [hsum.sum_le_tsum (Finset.range (m + 1))
    (fun k hk => suzukiLayer_one_two_odd_nonneg hs k)]

theorem upperRosserDensity_at_natCeil_of_allDepth
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (S : BoundingSieve)
    {C K d Δ : ℝ} (hall : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (D : ℕ) (s : ℝ)
    (hD : 2 ≤ D) (hslo : 3 / 2 ≤ s) (_hshi : s ≤ 4)
    (hsSigma : s ≤ sourceSigma (D : ℝ) d)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hcut : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let m : ℕ := S.prodPrimes.primeFactors.card
  let N : ℕ := 2 * m + 1
  have hNodd : Odd N := by dsimp [N]; exact ⟨m, by omega⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.odd_iff.mp hNodd]
    linarith
  have hSuzuki := hall N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hfinite := finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    H hH m (by linarith : 1 < s)
  have hVeq : suzukiVProduct S (z : ℝ) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold suzukiVProduct
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · intro hp
      exact ⟨hp, by simpa [z] using hcut p hp⟩
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    have hbase : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have hexp : 1 / s ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith : 0 < s)]
      linarith
    simpa [z] using Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact lt_of_lt_of_le (hcut p hp) hzD
  have hexact := upperRosserSuzukiExactBridge S D z (by omega) hlevel
    (by simpa [z] using hcut)
  dsimp only [N, m, z] at hSuzuki hexact ⊢
  rw [hVeq] at hSuzuki
  have hprod : 0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    rw [← hVeq]
    exact (suzukiVProduct_pos S (z : ℝ)).le
  calc
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
          suzukiActualT S
            (2 * S.prodPrimes.primeFactors.card + 1) D z := by
              simpa [z] using hexact
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (finiteSourceLayer 1 2
              (2 * S.prodPrimes.primeFactors.card + 1) s +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H
                (2 * S.prodPrimes.primeFactors.card + 1)
                (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          gcongr
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          have hf := hfinite
          dsimp [m] at hf
          nlinarith

theorem exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth
    (H : Section13HatLayers) {d Δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
    ∃ C1min : ℝ, 0 < C1min ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 Clow C : ℝ,
          0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
          ∀ (S : BoundingSieve) (K : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            ∀ D : ℕ, 2 ≤ D → ∀ s : ℝ,
              3 / 2 ≤ s → s ≤ 4 → s ≤ sourceSigma (D : ℝ) d →
              2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
              (∀ p ∈ S.prodPrimes.primeFactors,
                p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
              S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
                AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
                  (suzukiContinuousUpperFactor s +
                    C * Real.exp (Real.sqrt K) *
                      errorEnvelope H
                        (2 * S.prodPrimes.primeFactors.card + 1)
                        (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  obtain ⟨C1min, hC1min, hall⟩ :=
    exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source H hH hsrc
  refine ⟨C1min, hC1min, ?_⟩
  intro C1 hC1
  obtain ⟨C145, Clow, C, hC145, hClow, hC, hdepth⟩ := hall C1 hC1
  refine ⟨C145, Clow, C, hC145, hClow, hC, ?_⟩
  intro S K hK hlocal D hD s hslo hshi hsSigma hz2 hcut
  exact upperRosserDensity_at_natCeil_of_allDepth H hH S
    (hdepth S K hK hlocal) D s hD hslo hshi hsSigma hz2 hcut

end
end MathlibNt.SieveTheory
end

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiUpperRosserDensityEndpointDirect. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperRosserDensityEndpointDirect (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open Set Filter Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

noncomputable section

theorem HasDimensionOneLocalProductBound.avenueMono
    {S : BoundingSieve} {K K' : ℝ}
    (h : HasDimensionOneLocalProductBound S K) (hKK' : K ≤ K') :
    HasDimensionOneLocalProductBound S K' := by
  exact MathlibNt.SieveTheory.hasDimensionOneLocalProductBound_mono_K h hKK'

theorem real_level_to_natCeil_geometry
    {z Δ s : ℝ} (hz : 2 ≤ z) (hΔ : 0 < Δ)
    (hs : s = Real.log Δ / Real.log z) (hslo : 3 / 2 ≤ s) :
    let D := Nat.floor Δ + 1
    2 ≤ D ∧
      Δ < (D : ℝ) ∧
      z < (D : ℝ) ^ (1 / s) ∧
      2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
  have hzpos : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogzne : Real.log z ≠ 0 := ne_of_gt hlogz
  have hspos : 0 < s := by linarith
  have hsone : 1 ≤ s := by linarith
  have hΔeq : Δ = z ^ s := by
    rw [Real.rpow_def_of_pos hzpos, hs]
    have hcancel : Real.log z * (Real.log Δ / Real.log z) = Real.log Δ := by
      field_simp
    rw [hcancel, Real.exp_log hΔ]
  have hzΔ : z ≤ Δ := by
    rw [hΔeq]
    calc
      z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ z ^ s := Real.rpow_le_rpow_of_exponent_le hz1 hsone
  let D := Nat.floor Δ + 1
  have hD2 : 2 ≤ D := by
    dsimp [D]
    have : 2 ≤ Nat.floor Δ := Nat.le_floor (hz.trans hzΔ)
    omega
  have hΔD : Δ < (D : ℝ) := by
    dsimp [D]
    simpa using Nat.lt_floor_add_one Δ
  have hroot : Δ ^ (1 / s) = z := by
    rw [hΔeq, ← Real.rpow_mul hzpos.le]
    have hmul : s * (1 / s) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  have hrootlt : z < (D : ℝ) ^ (1 / s) := by
    rw [← hroot]
    exact Real.rpow_lt_rpow hΔ.le hΔD (by positivity)
  have hzceil : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
    have : (2 : ℕ) < ⌈(D : ℝ) ^ (1 / s)⌉₊ :=
      Nat.lt_ceil.mpr (hz.trans_lt hrootlt)
    omega
  exact ⟨hD2, hΔD, hrootlt, hzceil⟩

theorem dimensionOneUpperRosserDensityFundamentalLemma_of_suzuki_allDepth
    (H : Section13HatLayers) {d δ Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hsrc : SuzukiClaim145SourceParameters d δ Θ) :
    DimensionOneUpperRosserDensityFundamentalLemma := by
  obtain ⟨C1min, hC1min, hall⟩ :=
    exists_upperRosserDensity_at_natCeil_of_suzuki_allDepth H hH hsrc
  obtain ⟨C145, Clow, C, hC145, hClow, hC, hnat⟩ := hall C1min le_rfl
  intro K ρ hK hρ
  let K' : ℝ := max 2 K
  have hK' : 2 ≤ K' := le_max_left _ _
  have hKK' : K ≤ K' := le_max_right _ _
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨Dσ, hDσ1, hDσ⟩ :=
    exists_sourceSigma_fixed_lower_threshold d 4 hsrc.d_pos.le
  have herrEv := eventually_all_odd_depth_suzuki_error_upper_window
    H hH.toSection13HatContract (C := C) (K := K') (d := d) (Δ := δ) (ρ := ρ)
      hC0 hsrc.d_pos.le hsrc.hDelta_pos hρ
  obtain ⟨DE, hDE⟩ := eventually_atTop.1 herrEv
  let z₀ : ℝ := max 2 (max Dσ DE)
  refine ⟨z₀, ?_⟩
  intro S z Δ s hz₀ hz2 hΔ hlocal hcut hs hslo hshi
  have hzσ : Dσ ≤ z :=
    (le_max_left Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz₀)
  have hzE : DE ≤ z :=
    (le_max_right Dσ DE).trans ((le_max_right 2 (max Dσ DE)).trans hz₀)
  let D : ℕ := Nat.floor Δ + 1
  have hgeom := real_level_to_natCeil_geometry hz2 hΔ hs hslo
  dsimp only at hgeom
  have hD2 : 2 ≤ D := by simpa [D] using hgeom.1
  have hΔD : Δ < (D : ℝ) := by simpa [D] using hgeom.2.1
  have hzroot : z < (D : ℝ) ^ (1 / s) := by simpa [D] using hgeom.2.2.1
  have hzceil : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ := by simpa [D] using hgeom.2.2.2
  have hzD : z < (D : ℝ) := by
    have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ D by omega))
        ((div_le_one (by linarith : 0 < s)).2 (by linarith))
    exact hzroot.trans_le hrootD
  have hσ : 4 ≤ sourceSigma (D : ℝ) d := hDσ _ (hzσ.trans hzD.le)
  have hsσ : s ≤ sourceSigma (D : ℝ) d := hshi.trans hσ
  have hcutCeil : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
    intro p hp
    exact Nat.lt_ceil.mpr ((hcut p hp).trans_lt hzroot)
  have hlocal' : HasDimensionOneLocalProductBound S K' :=
    HasDimensionOneLocalProductBound.avenueMono hlocal hKK'
  have hmain := hnat S K' hK' hlocal' D hD2 s hslo hshi hsσ hzceil hcutCeil
  let N : ℕ := 2 * S.prodPrimes.primeFactors.card + 1
  have hNodd : Odd N := ⟨S.prodPrimes.primeFactors.card, by rfl⟩
  have herr := hDE (D : ℝ) (hzE.trans hzD.le) N hNodd s hslo hshi
  have hfactor :=
    suzukiContinuousUpperFactor_eq_jurkatRichertUpperLinearSieveFactor_of_sourceContract
      H hH hslo hshi
  have hV0 : 0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    apply Finset.prod_nonneg
    intro p hp
    have hpDvd : p ∣ S.prodPrimes :=
      (Nat.mem_primeFactors_of_ne_zero S.prodPrimes_ne_zero).mp hp |>.2
    exact sub_nonneg.mpr
      (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp) hpDvd).le
  dsimp only [D] at hmain ⊢
  dsimp only [N] at herr
  rw [hfactor] at hmain
  nlinarith

end
end MathlibNt.SieveTheory
end

/- Adapted from Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity. -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity :
    (let F : ℝ → ℝ := fun s =>
      if s ≤ 3 then 2 * Real.exp Real.eulerMascheroniConstant / s
      else 2 * Real.exp Real.eulerMascheroniConstant / s *
        (1 + intervalIntegral (fun t : ℝ => Real.log (t - 1) / t)
          (2 : ℝ) (s - 1) MeasureTheory.volume)
    ∀ K ρ : ℝ, 1 < K → 0 < ρ →
      ∃ z₀ : ℝ, ∀ (S : BoundingSieve) (z Δ s : ℝ),
        z₀ ≤ z → 2 ≤ z → 0 < Δ →
        MathlibNt.SieveTheory.SwitchingPrinciple.HasDimensionOneLocalProductBound S K →
        (∀ p ∈ S.prodPrimes.primeFactors, (p : ℝ) ≤ z) →
        s = Real.log Δ / Real.log z → 3 / 2 ≤ s → s ≤ 4 →
        S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight
          S.prodPrimes (Nat.floor Δ + 1)) ≤
          (F s + ρ) * S.prodPrimes.primeFactors.prod (fun p => 1 - S.nu p)) := by
  exact MathlibNt.SieveTheory.dimensionOneUpperRosserDensityFundamentalLemma_of_suzuki_allDepth
    MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatLayers
    MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne.jr1965Section13HatSourceContract
    (show MathlibNt.SieveTheory.SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) by
      constructor <;> norm_num)
end

end

/- AlderHead -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

def Above (A : Finset ℕ) (p : ℕ) := A.filter fun q => p < q
def From (A : Finset ℕ) (p : ℕ) := A.filter fun q => p ≤ q
def mass (A : Finset ℕ) := ∏ q ∈ A, q

@[simp] lemma mem_above : q ∈ Above A p ↔ q ∈ A ∧ p < q := mem_filter
@[simp] lemma mem_from : q ∈ From A p ↔ q ∈ A ∧ p ≤ q := mem_filter

lemma from_eq (hp : p ∈ A) : From A p = insert p (Above A p) := by
  ext x
  simp only [mem_from,mem_insert,mem_above]
  by_cases h : x = p
  · simp [h,hp]
  · simp only [h,false_or]
    exact and_congr_right fun _ => by omega

lemma mass_insert (hp : p ∉ A) : mass (insert p A) = p * mass A := prod_insert hp

lemma top (hp : p ∈ A) : mass (From A p) = p*mass (Above A p) := by
  rw [from_eq hp,mass_insert (by simp)]

lemma mass_union (h : Disjoint A B) : mass (A∪B) = mass A * mass B := prod_union h

lemma order (h' : (Above A p).Nonempty) :
    ∃ q ∈ A, p < q ∧ From A q = Above A p := by
  let q := (Above A p).min' h'
  have hq : q ∈ A ∧ p < q := mem_above.mp (min'_mem _ h')
  refine ⟨q,hq.1,hq.2,?_⟩
  ext x
  rw [mem_from]
  exact ⟨fun ⟨hx,hy⟩ => mem_above.mpr ⟨hx,hq.2.trans_le hy⟩,fun hx =>
    ⟨(mem_above.mp hx).1,min'_le _ _ hx⟩⟩

def Room (A : Finset ℕ) (D : ℕ) :=
  ∀ p ∈ A, mass (Above A p) * p^2 < D

lemma room (h : UpperRosserAdmissibleSet D A) (hP : ∀ p ∈ A, 0 < p) : Room A D := by
  intro p hp
  have had : ∀ q ∈ A, ¬ Even (From A q).card → mass (From A q)*q^2 < D := h
  by_cases he : Even (From A p).card
  · rw [from_eq hp,card_insert_of_notMem (by simp),Nat.even_add_one] at he
    have ht : (Above A p).Nonempty := by
      by_contra ht
      simp [not_nonempty_iff_eq_empty.mp ht] at he
    obtain ⟨q,hq,hp',hq'⟩ := order ht
    apply lt_of_le_of_lt _ (had q hq (by rwa [hq']))
    rw [hq']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp'.le _)
  · apply lt_of_le_of_lt _ (had p hp he)
    rw [top hp]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (hP p hp))

end
end Linnik2.Alder

end

/- AlderChoice -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

def Pick (R : ℕ) (A : Finset ℕ) (p : ℕ) : Prop := p * mass (Above A p) ≤ R

def Orderly (R : ℕ) (T A B : Finset ℕ) : Prop :=
  Disjoint A B ∧ A ∪ B = T ∧ ∀ p ∈ T, p ∈ A ↔ Pick R A p

lemma higher (h : ∀ q ∈ T, p < q) : Above (insert p T) p = T := by
  ext x
  simp only [mem_above, mem_insert]
  exact ⟨fun ⟨hx,e⟩ => hx.resolve_left e.ne', fun hx => ⟨Or.inr hx,h x hx⟩⟩

lemma above_insert (h : p ≤ q) : Above (insert p A) q = Above A q := by
  simp [Above,filter_insert,not_lt_of_ge h]

lemma Orderly.extend (h : Orderly R T A B) (hp : ∀ q ∈ T, p < q)
    (hy : p * mass A ≤ R) : Orderly R (insert p T) (insert p A) B := by
  obtain ⟨hd,rfl,h⟩ := h
  have ha : ∀ q ∈ A, p < q := fun q hq => hp q (mem_union_left _ hq)
  have hb : p ∉ B := fun hq => (hp p (mem_union_right _ hq)).false
  refine ⟨disjoint_insert_left.mpr ⟨hb,hd⟩,by simp,?_⟩
  intro q hq
  rcases mem_insert.mp hq with rfl|hq
  · simp [Pick,higher ha,hy]
  · have ht := hp q hq
    simp only [mem_insert,ht.ne',false_or,Pick,above_insert ht.le]
    exact h q hq

lemma Orderly.other (h : Orderly R T A B) (hp : ∀ q ∈ T, p < q)
    (hy : ¬p * mass A ≤ R) : Orderly R (insert p T) A (insert p B) := by
  obtain ⟨hd,rfl,h⟩ := h
  have ha : ∀ q ∈ A, p < q := fun q hq => hp q (mem_union_left _ hq)
  have hn : p ∉ A := fun hq => (ha p hq).false
  refine ⟨disjoint_insert_right.mpr ⟨hn,hd⟩,by simp,?_⟩
  intro q hq
  rcases mem_insert.mp hq with rfl|hq
  · have e : Above A q = A := filter_true_of_mem (fun x hx => ha x hx)
    simp [hn,Pick,e,hy]
  · exact h q hq

lemma Room.insert_below (h : Room (insert p T) D) (hp : ∀ q ∈ T, p < q) :
    Room T D ∧ mass T * p^2 < D := by
  refine ⟨?_,by simpa only [higher hp] using h p (mem_insert_self ..)⟩
  intro q hq
  simpa only [above_insert (hp q hq).le] using h q (mem_insert_of_mem hq)

theorem Room.split (h : Room T D) (hd : D ≤ R*S) (hr : 1 ≤ R) (hs : 1 ≤ S) :
    ∃ A B, Orderly R T A B ∧ mass A ≤ R ∧ mass B ≤ S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with hT|hT
    · subst T
      exact ⟨∅,∅,by simp [Orderly],by simpa [mass] using hr,by simpa [mass] using hs⟩
    let p := T.min' hT
    have hp : p ∈ T := T.min'_mem hT
    have ht : ∀ q ∈ T.erase p, p < q := by
      intro q hq
      obtain ⟨hn,hq⟩ := mem_erase.mp hq
      exact lt_of_le_of_ne (min'_le _ _ hq) hn.symm
    have hm : Room (insert p (T.erase p)) D := by rwa [insert_erase hp]
    obtain ⟨hh,hx⟩ := hm.insert_below ht
    obtain ⟨A,B,ho,ha,hb⟩ := ih (T.erase p) (erase_ssubset hp) hh
    by_cases hy : p*mass A ≤ R
    · exact ⟨insert p A,B,by rw [← insert_erase hp]; exact ho.extend ht hy,
        by rw [mass_insert (fun z => (ht p (ho.2.1 ▸ mem_union_left B z)).false)]; exact hy,hb⟩
    · refine ⟨A,insert p B,by rw [← insert_erase hp]; exact ho.other ht hy,ha,?_⟩
      rw [mass_insert (fun z => (ht p (ho.2.1 ▸ mem_union_right A z)).false)]
      by_contra! he
      have top := (hx.trans_le hd)
      have low := Nat.mul_le_mul (Nat.le_of_not_ge hy) he.le
      rw [← ho.2.1,mass_union ho.1] at top
      exact top.not_ge (by convert low using 1; ring)

end
end Linnik2.Alder

end

/- AlderUnique -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

lemma Orderly.unique_left (h : Orderly R T A B) (g : Orderly R T U V) : A = U := by
  let W := T.filter (fun p => ¬ (p ∈ A ↔ p ∈ U))
  have hi : ∀ a ∈ A, a ∈ T := by rw [← h.2.1]; exact fun _ => mem_union_left _
  have hj : ∀ a ∈ U, a ∈ T := by rw [← g.2.1]; exact fun _ => mem_union_left _
  by_cases hw : W.Nonempty
  · let p := W.max' hw
    obtain ⟨hp,hn⟩ := mem_filter.mp (W.max'_mem hw)
    have he : Above A p = Above U p := by
      ext x
      simp only [mem_above]
      by_cases hx : p < x
      · have hx' : x ∉ W := fun hz => hx.not_ge (W.le_max' x hz)
        suffices x ∈ A ↔ x ∈ U from and_congr_left fun _ => this
        exact not_not.mp (fun hz => hx' (mem_filter.mpr ⟨by
          by_cases hm : x ∈ A
          · exact hi x hm
          · exact hj x (by by_contra hc;exact hz (by simp [hm,hc])),hz⟩))
      · simp [hx]
    exfalso
    apply hn
    rw [h.2.2 p hp,g.2.2 p hp]
    exact by unfold Pick; rw [he]
  · ext p
    by_cases hp : p ∈ T
    · exact not_not.mp (fun hn => hw ⟨p,mem_filter.mpr ⟨hp,hn⟩⟩)
    · simp [mt (hi p) hp,mt (hj p) hp]

theorem Orderly.unique (h : Orderly R T A B) (g : Orderly R T U V) :
    A = U ∧ B = V := by
  have e := h.unique_left g
  subst U
  refine ⟨rfl,?_⟩
  ext p
  by_cases ha : p ∈ A
  · simp [disjoint_left.mp h.1 ha,disjoint_left.mp g.1 ha]
  · have eq : p ∈ A∪B ↔ p ∈ A∪V := by rw [h.2.1,g.2.1]
    simpa [ha] using eq

lemma Upper.split {T : Finset ℕ} (h : UpperRosserAdmissibleSet D T)
    (hp : ∀ p ∈ T, p.Prime) (hd : D ≤ R*S) (hr : 1 ≤ R) (hs : 1 ≤ S) :
    ∃ A B, Orderly R T A B ∧ mass A ≤ R ∧ mass B ≤ S :=
  (room h (fun p hp' => (hp p hp').pos)).split hd hr hs

end
end Linnik2.Alder

end

/- AlderJoin -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

def step (D : ℕ) (p : ℕ) (A : Finset ℕ) :=
  Even A.card ∨ mass A * p^2 < D

lemma test_insert (hd : ∀ q ∈ A, p < q) :
    UpperRosserAdmissibleSet D (insert p A) ↔
      step D p (insert p A) ∧ UpperRosserAdmissibleSet D A := by
  have hp : From (insert p A) p = insert p A :=
    by rw [from_eq (mem_insert_self ..),higher hd]
  have hq (q) (h : q ∈ A) : From (insert p A) q = From A q := by
    simp [From,filter_insert,not_le.mpr (hd q h)]
  change (∀ q ∈ insert p A, ¬Even (From (insert p A) q).card →
      mass (From (insert p A) q) * q^2 < D) ↔ _ ∧
        (∀ q ∈ A, ¬Even (From A q).card → mass (From A q) * q^2 < D)
  constructor
  · intro h
    have he := h p (mem_insert_self ..)
    rw [hp] at he
    refine ⟨or_iff_not_imp_left.mpr he,fun q h' => ?_⟩
    simpa only [hq q h'] using h q (mem_insert_of_mem h')
  · rintro ⟨hs,h⟩ q he
    rcases mem_insert.mp he with rfl|he
    · rw [hp]
      exact or_iff_not_imp_left.mp hs
    · rw [hq _ he]
      exact h q he

def Flow (R D : ℕ) (A B : Finset ℕ) : Prop :=
  UpperRosserAdmissibleSet D (A∪B) ∧ Orderly R (A∪B) A B

lemma flow_left (h : Disjoint A B) (hl : ∀ q ∈ A ∪ B, p < q) :
    Flow R D (insert p A) B ↔
      (step D p (insert p (A∪B)) ∧ p*mass A ≤ R) ∧ Flow R D A B := by
  have ha : ∀ q ∈ A, p < q := fun q hq => hl q (mem_union_left B hq)
  unfold Flow
  rw [insert_union,test_insert hl]
  constructor
  · rintro ⟨⟨hs,he⟩,ho⟩
    have hx := (ho.2.2 p (mem_insert_self ..)).mp (mem_insert_self ..)
    rw [Pick,higher ha] at hx
    refine ⟨⟨hs,hx⟩,he,h,rfl,?_⟩
    intro q hq
    have hh := hl q hq
    simpa only [mem_insert,hh.ne',false_or,Pick,above_insert hh.le] using
      ho.2.2 q (mem_insert_of_mem hq)
  · rintro ⟨⟨hs,hx⟩,he,ho⟩
    exact ⟨⟨hs,he⟩,ho.extend hl hx⟩

lemma flow_right (h : Disjoint A B) (hl : ∀ q ∈ A ∪ B, p < q) :
    Flow R D A (insert p B) ↔
      (step D p (insert p (A∪B)) ∧ ¬ p*mass A ≤ R) ∧ Flow R D A B := by
  have ha : ∀ q ∈ A, p < q := fun q hq => hl q (mem_union_left B hq)
  have h₁ : p ∉ A := fun hp => (ha p hp).false
  have h₂ : Above A p = A := filter_true_of_mem ha
  unfold Flow
  rw [union_insert,test_insert hl]
  constructor
  · rintro ⟨⟨hs,he⟩,ho⟩
    have hx := mt (ho.2.2 p (mem_insert_self ..)).mpr h₁
    rw [Pick,h₂] at hx
    exact ⟨⟨hs,hx⟩,he,h,rfl,fun q hq => ho.2.2 q (mem_insert_of_mem hq)⟩
  · rintro ⟨⟨hs,hx⟩,he,ho⟩
    exact ⟨⟨hs,he⟩,ho.other hl hx⟩

end
end Linnik2.Alder

end

/- AlderLabels -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

lemma size (hp : ∀ p ∈ A, 0 < p) (h : UpperRosserAdmissibleSet D A) (hd : 1 < D) :
    mass A < D := by
  rcases A.eq_empty_or_nonempty with rfl|hn
  · simpa [mass] using hd
  let p := A.min' hn
  have he : p ∈ A := A.min'_mem hn
  have hb : From A p = A := filter_true_of_mem (fun q hq => min'_le A q hq)
  have hz := top he
  rw [hb] at hz
  rw [hz,mul_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) p))
    (room h hp p he)

lemma length (hd : 1 < D) (hs : Squarefree t) (ht : UpperRosserAdmissible D t) : t < D := by
  have h := size (fun _ hz => (Nat.prime_of_mem_primeFactors hz).pos) ht hd
  rwa [mass,Nat.prod_primeFactors_of_squarefree hs] at h

def front (Y D : ℕ) :=
  Y.divisors.filter (fun q => UpperRosserAdmissible D q)

def row (Y R : ℕ) := Y.divisors.filter (fun r => r ≤ R)

def Accept (D R : ℕ) (r s : ℕ) :=
  r.Coprime s ∧ Flow R D r.primeFactors s.primeFactors

def pairs (Y D R S : ℕ) :=
  (row Y R ×ˢ row Y S).filter (fun z => Accept D R z.1 z.2)

@[simp] theorem mem_front : q ∈ front Y D ↔ q ∈ Y.divisors ∧ UpperRosserAdmissible D q :=
  mem_filter
@[simp] theorem mem_row : q ∈ row Y R ↔ q ∈ Y.divisors ∧ q ≤ R := mem_filter
@[simp] theorem mem_pairs : (r,s) ∈ pairs Y D R S ↔
    (r ∈ row Y R ∧ s ∈ row Y S) ∧ Accept D R r s :=
  mem_filter.trans (and_congr_left fun _ => mem_product)

lemma member (h : (r,s) ∈ pairs Y D R S) : r*s ∈ front Y D := by
  obtain ⟨⟨ha,hb⟩,hd,hu,_⟩ := mem_pairs.mp h
  obtain ⟨hr,hY⟩ := Nat.mem_divisors.mp (mem_row.mp ha).1
  have hs := (Nat.mem_divisors.mp (mem_row.mp hb).1).1
  refine mem_front.mpr ⟨Nat.mem_divisors.mpr ⟨hd.mul_dvd_of_dvd_of_dvd hr hs,hY⟩,?_⟩
  rwa [UpperRosserAdmissible,Nat.primeFactors_mul (Nat.pos_of_mem_divisors (mem_row.mp ha).1).ne'
    (Nat.pos_of_mem_divisors (mem_row.mp hb).1).ne']

lemma row_squarefree (hy : Squarefree Y) (hr : r ∈ row Y R) : Squarefree r :=
  hy.squarefree_of_dvd (Nat.mem_divisors.mp (mem_row.mp hr).1).1

lemma get_partition (h : (r,s) ∈ pairs Y D R S) :
    Orderly R (r*s).primeFactors r.primeFactors s.primeFactors := by
  obtain ⟨⟨ha,hb⟩,_,_,hu⟩ := mem_pairs.mp h
  have hr := Nat.pos_of_mem_divisors (mem_row.mp ha).1
  have hs := Nat.pos_of_mem_divisors (mem_row.mp hb).1
  rwa [Nat.primeFactors_mul hr.ne' hs.ne']

end
end Linnik2.Alder

end

/- AlderBijection -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

lemma unique (hy : Squarefree Y) (h : (r,s) ∈ pairs Y D R S)
    (h' : (i,j) ∈ pairs Y D R S) (he : r*s = i*j) : (r,s) = (i,j) := by
  have hx := get_partition h
  rw [he] at hx
  obtain ⟨ea,eb⟩ := hx.unique (get_partition h')
  have a := (mem_pairs.mp h).1
  have b := (mem_pairs.mp h').1
  have key : ∀ {n m V}, n ∈ row Y V → m ∈ row Y V → n.primeFactors = m.primeFactors → n=m := by
    intro n m V hn hm eq
    have e := Nat.prod_primeFactors_of_squarefree (row_squarefree hy hn)
    rw [eq,Nat.prod_primeFactors_of_squarefree (row_squarefree hy hm)] at e
    exact e.symm
  exact Prod.ext (key a.1 b.1 ea) (key a.2 b.2 eb)

lemma onto (hy : Squarefree Y) (hn : n ∈ front Y D) (hd : D ≤ R*S)
    (hr : 1 ≤ R) (hs : 1 ≤ S) :
    ∃ x ∈ pairs Y D R S, x.1*x.2=n := by
  obtain ⟨hv,ha⟩ := mem_front.mp hn
  have hdv := (Nat.mem_divisors.mp hv).1
  have hsq := hy.squarefree_of_dvd hdv
  have hp : ∀ q ∈ n.primeFactors, q.Prime := fun _ => Nat.prime_of_mem_primeFactors
  obtain ⟨A,B,ho,h₁,h₂⟩ := Upper.split ha hp hd hr hs
  have eu := ho.2.1
  have ef : mass A*mass B = n := by
    rw [← mass_union ho.1,eu,mass,Nat.prod_primeFactors_of_squarefree hsq]
  have em (T : Finset ℕ) (ht : T ⊆ n.primeFactors) :
      (mass T).primeFactors = T := Nat.primeFactors_prod fun i hi => hp i (ht hi)
  have ea := em A (by rw [←eu];exact subset_union_left)
  have eb := em B (by rw [←eu];exact subset_union_right)
  have hm : mass A*mass B ∣ Y := by rwa [ef]
  have h₃ := (dvd_mul_right (mass A) (mass B)).trans hm
  have h₄ := (dvd_mul_left (mass B) (mass A)).trans hm
  have hc : (mass A).Coprime (mass B) := by
    rw [← Nat.disjoint_primeFactors (ne_zero_of_dvd_ne_zero hy.ne_zero h₃)
      (ne_zero_of_dvd_ne_zero hy.ne_zero h₄),ea,eb]
    exact ho.1
  refine ⟨(mass A,mass B),mem_pairs.mpr ⟨⟨mem_row.mpr ⟨Nat.mem_divisors.mpr
    ⟨h₃,hy.ne_zero⟩,h₁⟩,mem_row.mpr ⟨Nat.mem_divisors.mpr ⟨h₄,hy.ne_zero⟩,h₂⟩⟩,hc,?_⟩,ef⟩
  rw [ea,eb,Flow,eu]
  exact ⟨ha,ho⟩

theorem sum_front {G : Type} [AddCommMonoid G] (hy : Squarefree Y) (hd : D ≤ R*S)
    (hr : 1 ≤ R) (hs : 1 ≤ S) (f : ℕ → G) :
    (∑ x ∈ pairs Y D R S, f (x.1*x.2)) = ∑ d ∈ front Y D, f d := by
  refine sum_bij (fun x _ => x.1*x.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨r,s⟩ h
    exact member h
  · rintro ⟨r,s⟩ h ⟨i,j⟩ g e
    exact unique hy h g e
  · intro n hn
    obtain ⟨x,hx,e⟩ := onto hy hn hd hr hs
    exact ⟨x,hx,e⟩

end
end Linnik2.Alder

end

/- AlderBill -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

abbrev Sheet := Finset ℕ → Finset ℕ → ℝ
abbrev Leaf := Finset ℕ → ℝ

inductive Budget : Sheet → ℝ → Prop where
  | atom {u v : Leaf} (hu : ∀ x, |u x| ≤ 1) (hv : ∀ x, |v x| ≤ 1) :
      Budget (fun x y => u x * v y) 1
  | plus {f g : Sheet} {A B : ℝ} (hf : Budget f A) (hg : Budget g B) :
      Budget (fun x y => f x y + g x y) (A+B)
  | scale {f : Sheet} {A : ℝ} (c : ℝ) (hf : Budget f A) :
      Budget (fun x y => c*f x y) (|c| * A)
  | pad {f : Sheet} {A B : ℝ} (h : A ≤ B) (hf : Budget f A) : Budget f B

namespace Budget
variable {u v : Leaf} {f g : Sheet}

lemma nonneg (h : Budget f C) : 0 ≤ C := by
  induction h with
  | atom => exact zero_le_one
  | plus _ _ ih hg => exact add_nonneg ih hg
  | scale _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | pad h _ ih => exact ih.trans h

lemma zero : Budget (fun _ _ => 0) 0 := by
  have h := atom (u:=fun _ => 0) (v:=fun _ => 1) (by simp) (by simp)
  simpa using scale 0 h

lemma one : Budget (fun _ _ => 1) 1 := by
  simpa using atom (u:=fun _ => 1) (v:=fun _ => 1) (by simp) (by simp)

lemma map (h : Budget f C) (l r : Finset ℕ → Finset ℕ) :
    Budget (fun x y => f (l x) (r y)) C := by
  induction h with
  | atom h g => exact atom (fun x => h (l x)) (fun y => g (r y))
  | plus _ _ ih hg => exact plus ih hg
  | scale c _ ih => exact scale c ih
  | pad h _ ih => exact pad h ih

lemma mix (h : Budget f C) (hu : ∀ x, |u x| ≤ 1) (hv : ∀ x, |v x| ≤ 1) :
    Budget (fun x y => u x * v y * f x y) C := by
  induction h with
  | @atom p q a b =>
    have e : (fun x y => u x*v y*(p x*q y)) = fun x y => u x*p x*(v y*q y) := by
      funext; ring
    rw [e]
    exact atom (fun x => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (a x)).trans (hu x))
      (fun y => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (b y)).trans (hv y))
  | plus _ _ ih hg => simpa only [mul_add] using plus ih hg
  | scale c _ ih => simpa only [mul_left_comm c] using scale c ih
  | pad h _ ih => exact pad h ih

lemma mul (h : Budget f C) (k : Budget g E) :
    Budget (fun x y => f x y*g x y) (C*E) := by
  induction h with
  | atom a b => rw [one_mul];exact mix k a b
  | plus _ _ ih hg => simpa only [add_mul] using plus ih hg
  | scale c _ ih => simpa only [mul_assoc] using scale c ih
  | pad h _ ih => exact pad (mul_le_mul_of_nonneg_right h k.nonneg) ih

lemma add_many {I : Type} (S : Finset I) (u : I → Sheet)
    (h : ∀ i ∈ S, Budget (u i) C) :
    Budget (fun x y => ∑ i ∈ S, u i x y) (S.card*C) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert x s hs ih =>
    have k := (ih fun i h' => h i (mem_insert_of_mem h'))
    simpa only [sum_insert hs,card_insert_of_notMem hs,Nat.cast_add,Nat.cast_one, add_mul,one_mul,add_comm C] using plus (h x (mem_insert_self ..)) k
end Budget

end
end Linnik2.Alder

end

/- AlderFlag -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

abbrev Query := Finset ℕ → Finset ℕ → Prop

def test (P : Query) : Sheet := fun A B => if P A B then 1 else 0

def base (k : ℕ) := 3*(k:ℝ)+3
lemma base_le (k : ℕ) : 3 ≤ base k := by unfold base; linarith [Nat.cast_nonneg (α:=ℝ) k]
lemma base_ge (k : ℕ) : 1 ≤ base k := le_trans (by norm_num) (base_le k)

def Bill (k l : ℕ) (P : Query) := Budget (test P) (base k ^ l)

namespace Bill
variable {P Q : Query} {l m : ℕ}

lemma congr (h : Bill k l P) (he : ∀ x y, P x y ↔ Q x y) : Bill k l Q := by
  rwa [show Q = P by funext x y; exact propext (he x y).symm]

lemma comp (h : Bill k l P) (f g : Finset ℕ → Finset ℕ) :
    Bill k l (fun x y => P (f x) (g y)) := Budget.map h f g

lemma pad (h : Bill k l P) (he : l ≤ m) : Bill k m P :=
  Budget.pad (pow_le_pow_right₀ (base_ge k) he) h

lemma col (P : Finset ℕ → Prop) : Bill k 0 (fun _ y => P y) := by
  unfold Bill test
  rw [pow_zero]
  simpa using Budget.atom (u:=fun _ => 1) (v:=fun y => if P y then 1 else 0) (by simp)
    (by intro y; split <;> norm_num)

lemma row (P : Finset ℕ → Prop) : Bill k 0 (fun x _ => P x) := by
  unfold Bill test
  rw [pow_zero]
  simpa using Budget.atom (v:=fun _ => 1) (u:=fun x => if P x then 1 else 0) (by
    intro x; split <;> norm_num) (by simp)

lemma both (h : Bill k l P) (g : Bill k m Q) : Bill k (l+m) (fun x y => P x y ∧ Q x y) := by
  have e : test (fun x y => P x y ∧ Q x y) = fun x y => test P x y * test Q x y := by
    funext x y
    by_cases hp : P x y <;> simp [test,hp]
  unfold Bill
  rw [e,pow_add]
  exact Budget.mul h g

lemma neg (h : Bill k l P) : Bill k (l+1) (fun x y => ¬ P x y) := by
  have e : test (fun x y => ¬ P x y) = fun x y => 1+ -1 * test P x y := by
    funext x y
    simp only [test]
    by_cases hp : P x y <;> norm_num [hp]
  unfold Bill
  rw [e]
  apply Budget.pad _ (Budget.plus Budget.one (Budget.scale (-1) h))
  rw [abs_neg,abs_one,one_mul,pow_succ]
  linarith only [one_le_pow₀ (base_ge k) (n:=l),
    mul_le_mul_of_nonneg_left (base_le k) (pow_nonneg (zero_le_one.trans (base_ge k)) l)]

lemma any (h : Bill k l P) (g : Bill k m Q) : Bill k (l+m+3) (fun x y => P x y ∨ Q x y) := by
  have hl : l+1+(m+1)+1 = l+m+3 := by omega
  rw [← hl]
  exact (h.neg.both g.neg).neg.congr fun x y => by tauto

end Bill

end
end Linnik2.Alder

end

/- AlderCompare -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

lemma Budget.turn {f : Sheet} (h : Budget f C) : Budget (fun x y => f y x) C := by
  induction h with
  | atom a b => simpa only [mul_comm] using Budget.atom b a
  | plus _ _ ih hg => exact Budget.plus ih hg
  | scale c _ ih => exact Budget.scale c ih
  | pad h _ ih => exact Budget.pad h ih

namespace Bill
open Ribbon
variable {P : Query} {f g : Finset ℕ → ℕ}

lemma turn (h : Bill k i P) : Bill k i (fun x y => P y x) := Budget.turn h

lemma value [NeZero X] {x y : ℕ} (hx : x < X) (hy : y < X) :
    halfMask X ((y:ℤ)-x) = if x ≤ y then 1 else 0 := by
  split
  next hh =>
    rw [← Int.ofNat_sub hh]
    exact half_in _ ((Nat.sub_le ..).trans_lt hy)
  next hh => exact half_out (by omega) (by omega)

theorem le [NeZero X] (hk : 4*X ≤ 2^k) (hf : ∀ x, f x < X) (hg : ∀ y, g y < X) :
    Bill k 1 (fun x y => f x ≤ g y) := by
  have hx := NeZero.pos X
  have hp : 0 < k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero] at hk
    omega
  obtain ⟨n,hn,u,v,hu,hv,he⟩ := portal_sep hk
  have h : Budget (fun x y => ∑ i : Fin n, v i (f x)*u i (g y)) ((n:ℝ)*1) := by
    simpa only [card_univ,Fintype.card_fin] using Budget.add_many univ
      (fun i x y => v i (f x)*u i (g y))
      (fun i _ => Budget.atom (fun x => hv i (f x)) (fun y => hu i (g y)))
  have eq : test (fun x y => f x ≤ g y) =
      fun x y => (3*(k:ℝ)/n) * ∑ i : Fin n, v i (f x)*u i (g y) := by
    funext x y
    have e := he (g y) (f x)
    rw [portal,value (hf x) (hg y),expect_eq_sum_div_card,card_univ,Fintype.card_fin] at e
    simp only [mul_comm (v _ _)]
    rw [test]
    have e' := (div_eq_div_iff (by positivity) (by positivity)).mp e
    field_simp
    by_cases hz : f x ≤ g y <;> simpa [hz] using e'.trans (mul_comm ..)
  unfold Bill
  rw [eq,pow_one]
  apply Budget.pad _ (Budget.scale _ h)
  rw [abs_of_nonneg (by positivity),mul_one,div_mul_cancel₀ _ (by positivity),base]
  linarith

end Bill

end
end Linnik2.Alder

end

/- AlderUnit -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

def firstPt (X : ℕ) (A : Finset ℕ) :=
  if h : A.Nonempty then min (A.min' h) (X-1) else X

def smaller (X : ℕ) (A : Finset ℕ) := A.erase (firstPt X A)

def face (X D : ℕ) (A B : Finset ℕ) :=
  Even (A.card+B.card) ∨ (mass A*(firstPt X A)^2)*mass B ≤ D-1

lemma face_eq (h : Disjoint A B) (hd : 0 < D) :
    face X D A B ↔ step D (firstPt X A) (A∪B) := by
  rw [face,step,card_union_of_disjoint h,mass_union h,
    mul_right_comm _ ((firstPt X A)^2),Nat.le_sub_one_iff_lt hd]

namespace Bill
variable [NeZero X]

theorem times (hk : 4*X ≤ 2^k) (h : R+1 < X) (f g : Finset ℕ → ℕ) :
    Bill k 4 (fun x y => f x*g y ≤ R) := by
  have hf : ∀ x, min (f x) (R+1) < X := fun x => (min_le_right ..).trans_lt h
  have hg : ∀ y, R/g y < X := fun y => (Nat.div_le_self ..).trans_lt (by omega)
  apply ((col (fun y => g y=0)).any (le hk hf hg)).congr
  intro x y
  by_cases h₀ : g y = 0
  · simp [h₀]
  · have hv := Nat.div_le_self R (g y)
    rw [or_iff_right h₀,← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h₀)]
    omega

lemma parity : Bill k 5 (fun x y => Even (x.card+y.card)) := by
  have hl := row (k:=k) (fun x => Even x.card)
  have hr := col (k:=k) (fun y => Even y.card)
  apply ((hl.both hr).any (hl.neg.both hr.neg)).congr
  intro x y
  rw [Nat.even_add]
  tauto

lemma faced (hk : 4*X ≤ 2^k) (hd : D < X) (hd' : 0 < D) :
    Bill k 12 (face M D) := by
  exact parity.any (times hk (R:=D-1) (by omega) (fun x => mass x*(firstPt M x)^2) mass)

end Bill

end
end Linnik2.Alder

end

/- AlderRoute -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

def enter (M R : ℕ) (A B : Finset ℕ) :=
  firstPt M A < firstPt M B ∧ mass A ≤ R

def leave (M R : ℕ) (A B : Finset ℕ) :=
  firstPt M B < firstPt M A ∧ ¬ mass A * firstPt M B ≤ R

def walk (M D R : ℕ) : ℕ → Query
| 0 => fun _ _ => True
| n+1 => fun A B =>
    (A = ∅ ∧ B = ∅) ∨
    (enter M R A B ∧ face M D A B ∧ walk M D R n (smaller M A) B) ∨
    (leave M R A B ∧ face M D B A ∧ walk M D R n A (smaller M B))

def fare : ℕ → ℕ
| 0 => 0
| n+1 => fare n + fare n + 39

lemma firstPt_bound (M : ℕ) (A : Finset ℕ) : firstPt M A < M+1 := by
  rw [firstPt]
  split
  · exact (min_le_right ..).trans_lt (by omega)
  · omega

namespace Bill
lemma priority (hk : 4*(M+1) ≤ 2^k) :
    Bill k 2 (fun A B => firstPt M A < firstPt M B) :=
  ((le hk (firstPt_bound M) (firstPt_bound M)).turn.neg).congr fun _ _ => not_le

lemma entrance (hk : 4*(M+1) ≤ 2^k) : Bill k 2 (enter M R) :=
  (priority hk).both (row (fun x => mass x ≤ R))

lemma exit_bill (hk : 4*(M+1) ≤ 2^k) (hr : R < M) : Bill k 7 (leave M R) :=
  (priority hk).turn.both (times hk (R:=R) (by omega) mass (firstPt M)).neg

theorem journey (hk : 4*(M+1) ≤ 2^k) (hd : D ≤ M) (hd' : 0 < D)
    (hr : R < M) (n : ℕ) : Bill k (fare n) (walk M D R n) := by
  induction n with
  | zero => exact row (fun _ => True)
  | succ n ih =>
    have ev := faced (M:=M) hk (show D < M+1 by omega) hd'
    have s := (entrance (R:=R) hk).both (ev.both (ih.comp (smaller M) id))
    have t := (exit_bill hk hr).both (ev.turn.both (ih.comp id (smaller M)))
    have b := (row (k:=k) (fun x => x = ∅)).both (col (fun x => x = ∅))
    exact (b.any (s.any t)).pad (by rw [fare];omega)
end Bill

end
end Linnik2.Alder

end

/- AlderStep -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

lemma chopped (hp : p < M) (hl : ∀ q ∈ A, p < q) (hm : ∀ q ∈ A, q < M) :
    firstPt M (insert p A) = p ∧ smaller M (insert p A) = A ∧ p < firstPt M A := by
  have hz : p ∉ A := fun he => (hl p he).false
  have ha : (insert p A).Nonempty := ⟨p,mem_insert_self ..⟩
  have eq : (insert p A).min' ha = p := by
    apply le_antisymm (min'_le _ p (mem_insert_self ..))
    rcases mem_insert.mp (min'_mem _ ha) with h|h
    · exact h.ge
    · exact (hl _ h).le
  have h : firstPt M (insert p A) = p := by
    rw [firstPt,dite_eq_left ha,eq,min_eq_left (show p ≤ M-1 by omega)]
  refine ⟨h,by rw [smaller,h,erase_insert hz],?_⟩
  rw [firstPt]
  split
  next e =>
    rw [lt_min_iff]
    have e₁ := hl _ (min'_mem A e)
    have e₂ := hm _ (min'_mem A e)
    exact ⟨e₁,by omega⟩
  next => exact hp

lemma walk_left (h : Disjoint A B) (hl : ∀ q ∈ A∪B, p < q) (hp : p < M)
    (hm : ∀ q ∈ A∪B, q < M) (hd : 0 < D)
    (hi : walk M D R n A B ↔ Flow R D A B) :
    walk M D R (n+1) (insert p A) B ↔ Flow R D (insert p A) B := by
  have ha : ∀ q ∈ A, p < q := fun q hq => hl q (mem_union_left _ hq)
  have hb : ∀ q ∈ B, p < q := fun q hq => hl q (mem_union_right _ hq)
  obtain ⟨he,hs,_⟩ := chopped hp ha (fun q hq => hm q (mem_union_left B hq))
  have ht := (chopped hp hb (fun q hq => hm q (mem_union_right A hq))).2.2
  have h₀ : p ∉ A := fun hz => (ha _ hz).false
  have h₁ : p ∉ B := fun hz => (hb _ hz).false
  rw [walk,flow_left h hl]
  simp only [enter,leave,he,hs,hi,mass_insert h₀,face_eq (disjoint_insert_left.mpr ⟨h₁,h⟩) hd,
    insert_union,insert_ne_empty,ht,ht.not_gt]
  tauto

lemma walk_right (h : Disjoint A B) (hl : ∀ q ∈ A∪B, p < q) (hp : p < M)
    (hm : ∀ q ∈ A∪B, q < M) (hd : 0 < D)
    (hi : walk M D R n A B ↔ Flow R D A B) :
    walk M D R (n+1) A (insert p B) ↔ Flow R D A (insert p B) := by
  have ha : ∀ q ∈ A, p < q := fun q hq => hl q (mem_union_left _ hq)
  have hb : ∀ q ∈ B, p < q := fun q hq => hl q (mem_union_right _ hq)
  obtain ⟨he,hs,_⟩ := chopped hp hb (fun q hq => hm q (mem_union_right A hq))
  have ht := (chopped hp ha (fun q hq => hm q (mem_union_left B hq))).2.2
  have h₀ : p ∉ A := fun hz => (ha _ hz).false
  rw [walk,flow_right h hl]
  simp only [enter,leave,he,hs,hi,mul_comm (mass A) p,face_eq (disjoint_insert_left.mpr ⟨h₀,h.symm⟩) hd,
    insert_union,union_comm B A,insert_ne_empty,ht,ht.not_gt]
  tauto

end
end Linnik2.Alder

end

/- AlderRun -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

lemma flow_nil : Flow R D ∅ ∅ := by
  simp [Flow,Orderly,UpperRosserAdmissibleSet]

theorem walk_iff (h : Disjoint A B) (hm : ∀ q ∈ A∪B, q < M) (hd : 0 < D)
    (hc : (A∪B).card ≤ n) : walk M D R n A B ↔ Flow R D A B := by
  induction n generalizing A B with
  | zero =>
    rw [Nat.le_zero,card_eq_zero,union_eq_empty] at hc
    obtain ⟨rfl,rfl⟩ := hc
    simp [walk,flow_nil]
  | succ n ih =>
    rcases (A∪B).eq_empty_or_nonempty with he|he
    · obtain ⟨rfl,rfl⟩ := union_eq_empty.mp he
      simp [walk,flow_nil]
    let p := (A∪B).min' he
    have hp : p ∈ A∪B := min'_mem _ _
    have ht := hm _ hp
    have ha : ∀ q ∈ (A∪B).erase p, p < q := by
      intro q hq
      have hz := mem_erase.mp hq
      exact lt_of_le_of_ne (min'_le _ _ hz.2) hz.1.symm
    have hg : ∀ q ∈ (A∪B).erase p, q < M := fun q hq => hm q (mem_of_mem_erase hq)
    have hx : ((A∪B).erase p).card ≤ n := by rw [card_erase_of_mem hp];omega
    rcases mem_union.mp hp with e|e
    · have ez := disjoint_left.mp h e
      have hf : (A∪B).erase p = (A.erase p) ∪ B := by
        rw [erase_union_distrib,erase_eq_of_notMem ez]
      rw [hf] at ha hg hx
      have h₁ := h.mono_left (erase_subset p A)
      simpa only [insert_erase e] using walk_left h₁ ha ht hg hd (ih h₁ hg hx)
    · have ez := disjoint_left.mp h.symm e
      have hf : (A∪B).erase p = A ∪ (B.erase p) := by
        rw [erase_union_distrib,erase_eq_of_notMem ez]
      rw [hf] at ha hg hx
      have h₁ := h.mono_right (erase_subset p B)
      simpa only [insert_erase e] using walk_right h₁ ha ht hg hd (ih h₁ hg hx)

end
end Linnik2.Alder

end

/- AlderSum -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

def pulse (d : ℕ) : ℝ := if Even d.primeFactors.card then 1 else -1

@[simp] lemma abs_pulse (d : ℕ) : |pulse d| = 1 := by unfold pulse; split <;> simp

lemma pulse_mul (hr : r ≠ 0) (hs : s ≠ 0) (hc : r.Coprime s) :
    pulse (r*s) = pulse r * pulse s := by
  unfold pulse
  rw [Nat.primeFactors_mul hr hs,card_union_of_disjoint ((Nat.disjoint_primeFactors hr hs).mpr hc)]
  simp only [Nat.even_add]
  by_cases ha : Even r.primeFactors.card <;> by_cases hb : Even s.primeFactors.card <;>
    simp [ha,hb]

lemma rosser_sum (hy : Squarefree Y) (hd : 1 < D) (f : ℕ → ℝ) :
    (∑ d ∈ Y.divisors, upperRosserWeight Y D d * f d) =
    ∑ d ∈ front Y D, pulse d * f d := by
  rw [front,sum_filter]
  refine sum_congr rfl fun d hd' => ?_
  have hs := hy.squarefree_of_dvd (Nat.mem_divisors.mp hd').1
  by_cases hz : UpperRosserAdmissible D d
  · simp [upperRosserWeight,pulse,hd',hz,length hd hs hz]
  · simp [upperRosserWeight,hz]

lemma row_dvd (h : r ∈ row Y R) : r ∣ Y := (Nat.mem_divisors.mp (mem_row.mp h).1).1

lemma row_pos (h : r ∈ row Y R) : 0 < r := Nat.pos_of_mem_divisors (mem_row.mp h).1

lemma row_sub (h : r ∈ row Y R) : r.primeFactors ⊆ Y.primeFactors :=
  Nat.primeFactors_mono (row_dvd h) (Nat.mem_divisors.mp (mem_row.mp h).1).2

end
end Linnik2.Alder

end

/- AlderFold -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

structure Control (Y D R S M n : ℕ) : Prop where
  free : Squarefree Y
  pos : 1 < D
  room : D ≤ R*S
  low : 1 ≤ R
  high : 1 ≤ S
  prime : ∀ q ∈ Y.primeFactors, q < M
  few : ∀ d ∈ Y.divisors, d ≤ R*S → d.primeFactors.card ≤ n

theorem Control.route (h : Control Y D R S M n)
    (hr : r ∈ row Y R) (hs : s ∈ row Y S) (hc : r.Coprime s) :
    walk M D R n r.primeFactors s.primeFactors ↔ Flow R D r.primeFactors s.primeFactors := by
  have hz := (row_pos hr).ne'
  have hw := (row_pos hs).ne'
  refine walk_iff ((Nat.disjoint_primeFactors hz hw).mpr hc) (fun q hq =>
    h.prime q (union_subset (row_sub hr) (row_sub hs) hq)) (by have := h.pos; omega) ?_
  rw [← Nat.primeFactors_mul hz hw]
  exact h.few (r*s) (Nat.mem_divisors.mpr
    ⟨hc.mul_dvd_of_dvd_of_dvd (row_dvd hr) (row_dvd hs),h.free.ne_zero⟩)
    (Nat.mul_le_mul (mem_row.mp hr).2 (mem_row.mp hs).2)

def gate (u : Sheet) (r s : ℕ) : ℝ :=
  if r.Coprime s then pulse r * pulse s * u r.primeFactors s.primeFactors else 0

theorem Control.fold (h : Control Y D R S M n) (f : ℕ → ℝ) :
    (∑ d ∈ Y.divisors, upperRosserWeight Y D d * f d) =
    ∑ r ∈ row Y R, ∑ s ∈ row Y S, gate (test (walk M D R n)) r s * f (r*s) := by
  rw [rosser_sum h.free h.pos,← sum_front h.free h.room h.low h.high,
    pairs,sum_filter,sum_product]
  refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
  dsimp only
  by_cases hc : r.Coprime s
  · simp only [Accept,gate,test,ite_eq_left hc,and_iff_right hc,h.route hr hs hc,
      pulse_mul (row_pos hr).ne' (row_pos hs).ne' hc,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  · simp [Accept,gate,hc]

end
end Linnik2.Alder

end

/- AlderAttach -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

def root (H Y : ℕ) := (Icc 1 H).filter (fun u => u.Coprime Y)

def deck (H Y R : ℕ) := (root H Y ×ˢ row Y R).image (fun z => z.1*z.2)

def trunk (Y a : ℕ) : ℕ := a / (a.gcd Y)
def twig (Y a : ℕ) := a.gcd Y

lemma deck_mem (hu : t ∈ root H Y) (hr : r ∈ row Y R) : t*r ∈ deck H Y R :=
  mem_image.mpr ⟨(t,r),mem_product.mpr ⟨hu,hr⟩,rfl⟩

lemma deck_sub (H Y R : ℕ) : deck H Y R ⊆ Icc 1 (H*R) := by
  intro a ha
  obtain ⟨⟨u,r⟩,hur,rfl⟩ := mem_image.mp ha
  obtain ⟨hu,hr⟩ := mem_product.mp hur
  obtain ⟨hu,h'⟩ := mem_Icc.mp (mem_filter.mp hu).1
  exact mem_Icc.mpr ⟨Nat.mul_pos hu (row_pos hr),Nat.mul_le_mul h' (mem_row.mp hr).2⟩

lemma twig_eq (hu : t ∈ root H Y) (hr : r ∈ row Y R) : twig Y (t*r) = r := by
  have h := (mem_filter.mp hu).2
  rw [twig,mul_comm,Nat.Coprime.gcd_mul_right_cancel _ h, Nat.gcd_eq_left (row_dvd hr)]

lemma trunk_eq (hu : t ∈ root H Y) (hr : r ∈ row Y R) : trunk Y (t*r) = t := by
  change t*r / twig Y (t*r) = t
  rw [twig_eq hu hr,Nat.mul_div_cancel _ (row_pos hr)]

lemma root_mem (ha : t ∈ deck H Y R) : trunk Y t ∈ Icc 1 H := by
  obtain ⟨⟨u,r⟩,hur,rfl⟩ := mem_image.mp ha
  obtain ⟨hu,hr⟩ := mem_product.mp hur
  dsimp only
  rw [trunk_eq hu hr]
  exact (mem_filter.mp hu).1

lemma deck_sum (H Y R : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ deck H Y R, f a) = ∑ u ∈ root H Y, ∑ r ∈ row Y R, f (u*r) := by
  rw [deck,sum_image,sum_product]
  rintro ⟨u,r⟩ h ⟨v,s⟩ g e
  obtain ⟨hu,hr⟩ := mem_product.mp h
  obtain ⟨hv,hs⟩ := mem_product.mp g
  change u*r=v*s at e
  exact Prod.ext ((trunk_eq hu hr).symm.trans ((congrArg (trunk Y) e).trans (trunk_eq hv hs)))
    ((twig_eq hu hr).symm.trans ((congrArg (twig Y) e).trans (twig_eq hv hs)))

end
end Linnik2.Alder

end

/- AlderCollect -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

abbrev Grid := ℕ → ℕ → ℝ

def collect (R S : ℕ) (z : Grid) (q : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S, if a*b=q then z a b else 0

lemma collect_sum {K : Type} [Semiring K] (R S : ℕ) (z : ℕ → ℕ → K) (P : ℕ → K) :
    (∑ v ∈ Icc 1 (R*S),
      (∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S, if a*b=v then z a b else 0) * P v) =
      ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S, z a b * P (a*b) := by
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
  obtain ⟨hb,hb'⟩ := mem_Icc.mp hb
  have hm : a*b ∈ Icc 1 (R*S) := mem_Icc.mpr
    ⟨Nat.mul_pos ha hb,Nat.mul_le_mul ha' hb'⟩
  rw [sum_ite_eq,ite_eq_left hm]

lemma collect_series (R S : ℕ) (z : Grid) (m : ℤ) :
    series (R*S) (collect R S z) m =
      ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S, z a b * if ((a*b:ℕ):ℤ) ∣ m then 1 else 0 := by
  refine Eq.trans ?_ (collect_sum R S z (fun q => if (q:ℤ) ∣ m then 1 else 0))
  simp only [series,collect,mul_ite,mul_one,mul_zero]

lemma collect_cost {z : Grid} (h : Skew.Budget X C) (hq : q ∈ Icc 1 X)
    (he : 0 ≤ E) (hz : ∀ a ∈ Icc 1 R, ∀ b ∈ Icc 1 S, |z a b| ≤ E) :
    |collect R S z q| ≤ C^2*E := by
  rw [← Real.norm_eq_abs]
  unfold collect
  refine UnitHeight.sparse_cost (mem_Icc.mp hq).1 (h.short hq) _ E he ?_
  intro a ha b hb hne
  split
  next hq' =>
    rw [← hq',Real.norm_eq_abs]
    exact ⟨dvd_mul_right _ _,dvd_mul_left _ _,hz a ha b hb⟩
  next e => exact (hne (ite_eq_right e)).elim

end
end Linnik2.Alder

end

/- AlderWeave -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

structure Loom where
  left : ℕ → ℝ
  right : ℕ → ℝ
  lo : ℕ → Finset ℕ
  hi : ℕ → Finset ℕ

namespace Loom

variable (t : Loom)

def weave (u : Sheet) (r s : ℕ) : ℝ :=
  if r.Coprime s then t.left r * t.right s * u (t.lo r) (t.hi s) else 0

def total (R S : ℕ) (u : Sheet) := collect R S (t.weave u)

def pair (R S : ℕ) (α : ℕ → ℝ) (F : ℕ → ℕ → ℂ) (u : Sheet) : ℂ :=
  bilinear (R*S) α (t.total R S u) F

lemma plus (u v : Sheet) :
    t.pair R S f F (fun x y => u x y + v x y) = t.pair R S f F u + t.pair R S f F v := by
  have ee (q : ℕ) : t.total R S (fun x y => u x y + v x y) q =
      t.total R S u q + t.total R S v q := by
    simp only [total,collect,← sum_add_distrib]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    unfold weave
    split_ifs <;> ring
  simp only [pair,bilinear,ee,Complex.ofReal_add,mul_add,add_mul,sum_add_distrib]

lemma scale (c : ℝ) (u : Sheet) :
    t.pair R S f F (fun x y => c*u x y) = c * t.pair R S f F u := by
  have ee (q : ℕ) : t.total R S (fun x y => c*u x y) q = c * t.total R S u q := by
    simp only [total,collect,mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    unfold weave
    split_ifs <;> ring
  simp only [pair,bilinear,ee,Complex.ofReal_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma pure (x y : Leaf) :
    t.pair R S f F (fun A B => x A * y B) =
      masked F (R*S) R S (fun q => (f q:ℂ)) (fun r => ↑(t.left r * x (t.lo r)))
        (fun s => ↑(t.right s * y (t.hi s))) := by
  unfold pair bilinear masked
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_assoc,← mul_sum]
  have eq : (∑ v ∈ Icc 1 (R*S), (t.total R S (fun A B => x A * y B) v:ℂ) * F q v) =
      ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 S,
        (t.weave (fun A B => x A * y B) a b:ℂ) * F q (a*b) := by
    simp only [total,collect,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero]
    rw [collect_sum]
  rw [eq]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  unfold weave
  split_ifs <;> push_cast <;> ring

end Loom

end
end Linnik2.Alder

end

/- AlderCharge -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

namespace Loom
variable {t : Loom}

structure Bounds (t : Loom) (R S : ℕ) (E : ℝ) : Prop where
  low : ∀ r ∈ Icc 1 R, |t.left r| ≤ E
  high : ∀ s ∈ Icc 1 S, |t.right s| ≤ 1
  pos : 0 ≤ E

lemma Bounds.unit (h : Bounds t R S E) (P : Query) :
    ∀ r ∈ Icc 1 R, ∀ s ∈ Icc 1 S, |t.weave (test P) r s| ≤ E := by
  intro r hr s hs
  unfold weave test
  split_ifs
  · rw [mul_one,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.high s hs)).trans (h.low r hr)
  · simpa using h.pos
  · simpa using h.pos

lemma Bounds.transfer (h : Bounds t R S E) (hc : 0 ≤ C) (ha : 0 ≤ a)
    (hf : ∀ q ∈ Icc 1 (R*S), |f q| ≤ C) (hB : Alder.Budget u b)
    (hF : ∀ α β γ : ℕ → ℂ, (∀ j, ‖α j‖ ≤ 1) → (∀ j, ‖β j‖ ≤ 1) →
      (∀ j, ‖γ j‖ ≤ 1) → ‖masked F (R*S) R S α β γ‖ ≤ a) :
    ‖t.pair R S f F u‖ ≤ b*(C*E*a) := by
  have he := h.pos
  induction hB with
  | @atom x y hx hy =>
    rw [pure,one_mul]
    have hz := High.rescale hF hc he (show (0:ℝ) ≤ 1 by norm_num)
      (fun q => (f q:ℂ)) (fun r => ↑(t.left r * x (t.lo r)))
      (fun s => ↑(t.right s * y (t.hi s)))
      (fun q hq => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hf q hq)
      (fun r hr => by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hx _)).trans (h.low r hr))
      (fun s hs => by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hy _)).trans (h.high s hs))
    rwa [mul_one] at hz
  | plus _ _ ih ig =>
    rw [plus,add_mul]
    exact (norm_add_le _ _).trans (add_le_add ih ig)
  | scale c _ ih =>
    rw [scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | pad hh _ ih => exact ih.trans (mul_le_mul_of_nonneg_right hh (by positivity))

end Loom

end
end Linnik2.Alder

end

/- AlderFit -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

def fit (H Y R S : ℕ) (f : ℕ → ℝ) : Loom where
  left := fun a => if a ∈ deck H Y R then f (trunk Y a)*pulse (twig Y a) else 0
  right := fun s => if s ∈ row Y S then pulse s else 0
  lo := fun a => (twig Y a).primeFactors
  hi := Nat.primeFactors

lemma fit_bounds (hf : ∀ a ∈ Icc 1 H, |f a| ≤ C) (hc : 0 ≤ C) (Y R S : ℕ) :
    (fit H Y R S f).Bounds (H*R) S C := by
  refine ⟨fun a _ => ?_,fun s _ => ?_,hc⟩
  · simp only [fit]
    split
    next ha => rw [abs_mul,abs_pulse,mul_one]; exact hf _ (root_mem ha)
    next => rwa [abs_zero]
  · simp only [fit]
    split <;> simp

lemma fit_eval (u : Sheet) (f : ℕ → ℝ) (ht : t ∈ root H Y) (hr : r ∈ row Y R)
    (hs : s ∈ row Y S) :
    (fit H Y R S f).weave u (t*r) s = f t * gate u r s := by
  have hc := Nat.Coprime.of_dvd_right (row_dvd hs) (mem_filter.mp ht).2
  simp only [fit,Loom.weave,deck_mem ht hr,hs,ite_true,trunk_eq ht hr,twig_eq ht hr,
    Nat.coprime_mul_iff_left,and_iff_right hc,gate,mul_ite,mul_zero,mul_assoc]

lemma fit_sum (u : Sheet) (f : ℕ → ℝ) (H Y R S : ℕ) (P : ℕ → ℝ) :
    (∑ a ∈ Icc 1 (H*R), ∑ s ∈ Icc 1 S, (fit H Y R S f).weave u a s * P (a*s)) =
      ∑ t ∈ root H Y, f t * ∑ r ∈ row Y R, ∑ s ∈ row Y S, gate u r s * P (t*(r*s)) := by
  rw [← sum_subset (deck_sub H Y R) (f:=fun a => ∑ s ∈ Icc 1 S,
    (fit H Y R S f).weave u a s * P (a*s)),deck_sum]
  · refine sum_congr rfl fun t ht => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have es : row Y S ⊆ Icc 1 S := fun _ hs => mem_Icc.mpr ⟨row_pos hs,(mem_row.mp hs).2⟩
    rw [mul_sum]
    refine Eq.trans (sum_subset es ?_).symm (sum_congr rfl (fun s hs => ?_))
    · intro s _ hn
      simp only [fit,Loom.weave,ite_eq_right hn,mul_zero,zero_mul,ite_self]
    · rw [fit_eval u f ht hr hs,mul_assoc,mul_assoc]
  · intro a _ hn
    simp [fit,Loom.weave,hn]

end
end Linnik2.Alder

end

/- AlderValue -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

def mark (d : ℕ) (m : ℤ) : ℝ := if (d:ℤ) ∣ m then 1 else 0

def strike (Y D : ℕ) (m : ℤ) : ℝ := ∑ d ∈ Y.divisors, upperRosserWeight Y D d * mark d m

lemma mark_mul (hc : r.Coprime s) (m : ℤ) : mark (r*s) m = mark r m * mark s m := by
  unfold mark
  simp only [Int.natCast_dvd,← hc.lcm_eq_mul,Nat.lcm_dvd_iff]
  by_cases ha : r ∣ m.natAbs <;> by_cases hb : s ∣ m.natAbs <;> simp [ha,hb]

lemma Control.eval (h : Control Y D R S M n) (ht : t.Coprime Y) (m : ℤ) :
    (∑ r ∈ row Y R, ∑ s ∈ row Y S,
      gate (test (walk M D R n)) r s * mark (t*(r*s)) m) = mark t m * strike Y D m := by
  rw [← h.fold (fun d => mark (t*d) m),strike,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [mark_mul (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hd) ht)]
  ring

end
end Linnik2.Alder

end

/- AlderProduct -/
section
namespace Linnik2.Alder
open Function Finset Real Filter MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open scoped BigOperators Classical Topology
noncomputable section
variable {A B T U V P Q : Finset ℕ} {p q i j k n r s t H M D R S X Y N L : ℕ}
variable {δ ε C E a b : ℝ}

open Linnik2.Skew GBLin GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap
variable {u v : Sheet} {F : ℕ → ℕ → ℂ} {f g : ℕ → ℝ}

def Detached (H Y : ℕ) (C : ℝ) (V : ℤ → ℝ) :=
  ∃ f : ℕ → ℝ, V = series H f ∧ (∀ a ∈ Icc 1 H, |f a| ≤ C) ∧
    ∀ a ∈ Icc 1 H, ¬a.Coprime Y → f a = 0

lemma rooted (hf : ∀ a ∈ Icc 1 H, ¬a.Coprime Y → f a = 0) (m : ℤ) :
    (∑ t ∈ root H Y, f t * mark t m) = series H f m := by
  refine (sum_subset (filter_subset _ _) ?_).trans ?_
  · intro a ha hn
    rw [hf a ha (fun h => hn (mem_filter.mpr ⟨ha,h⟩)),zero_mul]
  · simp only [series,mark,mul_ite,mul_one,mul_zero]

theorem Control.product (h : Control Y D R S M n)
    (hf : ∀ a ∈ Icc 1 H, ¬a.Coprime Y → f a = 0) :
    series (H*R*S) ((fit H Y R S f).total (H*R) S (test (walk M D R n))) =
      series H f * strike Y D := by
  funext m
  rw [Loom.total,collect_series,Pi.mul_apply]
  refine (fit_sum _ f H Y R S (fun a => mark a m)).trans ?_
  rw [← rooted hf,sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [h.eval (mem_filter.mp ha).2,mul_assoc]

end
end Linnik2.Alder

end
