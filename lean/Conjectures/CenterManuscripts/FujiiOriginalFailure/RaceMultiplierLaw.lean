import Conjectures.CenterManuscripts.FujiiOriginalFailure.RaceMultiplierPoisson
import Conjectures.CenterManuscripts.FujiiOriginalFailure.LevyCutoffs
import Conjectures.CenterManuscripts.FujiiOriginalFailure.VerticalDecay

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set Filter Complex MeasureTheory ProbabilityTheory
open scoped Topology
namespace Fujii


def raceSymbolMultiplier (a₁ r₁ a₂ r₂ d t : ℝ) : ℂ :=
  (mellinSymbol a₂ r₂ (vertical d t) / mellinSymbol a₂ r₂ d) /
    (mellinSymbol a₁ r₁ (vertical d t) / mellinSymbol a₁ r₁ d)

private lemma continuous_raceSymbolMultiplier {a₁ a₂ d : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hd : 0 < d) (r₁ r₂ : ℝ) :
    Continuous (raceSymbolMultiplier a₁ r₁ a₂ r₂ d) := by
  have hM {a : ℝ} (ha : 0 < a) (r : ℝ) : Continuous (fun t ↦ mellinSymbol a r (vertical d t)) :=
    (analyticOnNhd_mellinSymbol ha r).continuousOn.comp_continuous (by unfold vertical; fun_prop)
      (fun t ↦ by simpa [rightHalfPlane])
  exact ((hM ha₂ r₂).div_const _).div ((hM ha₁ r₁).div_const _)
    (fun t ↦ div_ne_zero (mellinSymbol_ne_zero a₁ r₁ (vertical d t))
      (mellinSymbol_ne_zero a₁ r₁ d))



theorem exists_raceSymbolMultiplier_law {a₁ r₁ a₂ r₂ d : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hd : 0 < d)
    (hD : ∀ v > 0, 0 ≤ levyDensityDiff a₁ r₁ a₂ r₂ d v) :
    ∃ P : ProbabilityMeasure ℝ, ∀ t : ℝ,
      charFun (P : Measure ℝ) t = raceSymbolMultiplier a₁ r₁ a₂ r₂ d t := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hlim : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hε⟩
  let b := levyDrift a₂ r₂ d - levyDrift a₁ r₁ d
  let T := levyTailDensity a₁ r₁ a₂ r₂ d
  let F (n : ℕ) := levyTruncFrontDensity a₁ r₁ a₂ r₂ d (ε n)
  have hmeas := measurable_levyDensityDiff a₁ r₁ a₂ r₂ d
  obtain ⟨Q,hQ⟩ := exists_charFun_compensated_density (D := T) (hmeas.indicator measurableSet_Ioi)
    (integrable_levyTailDensity ha₁ ha₂ hd r₁ r₂) (integrable_mul_levyTailDensity ha₁ ha₂ hd r₁ r₂)
    (levyTailDensity_nonneg hD) 0
  have hfront (n : ℕ) := exists_charFun_compensated_density (D := F n) (hmeas.indicator measurableSet_Ioc)
    (integrable_levyTruncFrontDensity ha₁ ha₂ hd (hε n) r₁ r₂)
    (integrable_mul_levyTruncFrontDensity ha₁ ha₂ hd (hε n) r₁ r₂)
    (levyTruncFrontDensity_nonneg (hε n).le hD) b
  choose P hP using hfront
  apply exists_raceTranslationLaw_of_tendsto (P := fun n ↦ ((P n : Measure ℝ) ∗ (Q : Measure ℝ)).toProbabilityMeasure)
    (continuous_raceSymbolMultiplier ha₁ ha₂ hd r₁ r₂).continuousAt
  intro t
  simp only [Measure.coe_toProbabilityMeasure, charFun_conv, hP, hQ, ofReal_zero, mul_zero, zero_add,
    ← Complex.exp_add]
  rw [raceSymbolMultiplier, vertical, mellinSymbol_ratio_div_ratio_eq_levyExp ha₁ ha₂ hd,
    integral_levyPhase_mul_densityDiff_eq_front_add_tail ha₁ ha₂ hd, ← add_assoc]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds.add ((tendsto_integral_levyTruncFrontDensity ha₁ ha₂ hd r₁ r₂ t).comp hlim)).add_const _)

end Fujii
