module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Dense
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.HaveI

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

private theorem filterLeLog_2 {u : ℕ → ℕ} (h : (valuationSubringInProof.inf u).SubringLamCondition R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.logHeightLeFinrank_2 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.logHeightLeFinrank_2 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.lamLePow_3, (UltrafilterFilterAtTopUniformOnData.FilterExpCondition_2.filterGtLog h.2.1).1.eventually_const_lt (half_lt_self pos),
    UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_gt_atTop 0] with i hi differentiableOnEqExp hJImpl
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ hJImpl] at differentiableOnEqExp
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [valuationSubringInProof.u] at differentiableOnEqExp
  linarith

theorem existsValuationSubringInf (u : ℕ → ℕ) : ∃ v : S.MetricSpaceBotGtMulActionRepData, (valuationSubringInProof.inf u).SubringLamCondition R → v.ModelCondition ∧ LogBoundInlConditionFilterRepData u v := by
  by_cases h : (valuationSubringInProof.inf u).SubringLamCondition R
  · obtain ⟨P⟩ := S.d.lamInProof_34 R.U R.hU u S.lam (S.tendstoGtLam_2.mono_left R.hU) (S.filterLeLog_2 h)
    obtain ⟨ι, hι, isMaximalIffAlgebraMap, val⟩ := mvPolynomialEqAeval_6 P
    exact ⟨haveIInProof_3 P ι, fun _ => ⟨haveIInProof_5 hι isMaximalIffAlgebraMap val, haveIInProof_4 hι val⟩⟩
  · let : IsCompleteCAT0 PUnit := { exists_mid_dist_sq_le := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarietiesImpl PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, limUnderAtTop := fun _ _ => 0 }, fun h' => absurd h' h⟩
end IndepCondition

end ArithmeticProofFramework.Ultralimits
