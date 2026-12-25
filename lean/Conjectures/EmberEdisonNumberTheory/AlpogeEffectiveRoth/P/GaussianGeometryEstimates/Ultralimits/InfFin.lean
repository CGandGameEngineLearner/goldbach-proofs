module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ExistsValuationSubringFin
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.ExistsValuationSubringInf

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
def surjectiveIffValuation : valuationSubringInProof → S.MetricSpaceBotGtMulActionRepData
  | .fin u => (S.existsValuationSubringFin u).choose
  | .inf u => (S.existsValuationSubringInf u).choose
def mvPolynomialEqAeval (u : ℕ → ℕ) : S.MvPolynomialAevalCondition → (S.surjectiveIffValuation (.fin u)).B := (S.existsValuationSubringFin u).choose_spec.choose
theorem finInProof_3 {u} (h : (valuationSubringInProof.fin u).SubringLamCondition R) : SurjTendstoLogFactorizationRepData u (S.surjectiveIffValuation (.fin u)) (S.mvPolynomialEqAeval u) :=
  ((S.existsValuationSubringFin u).choose_spec.choose_spec h).2
theorem infInProof_3 {u} (h : (valuationSubringInProof.inf u).SubringLamCondition R) : LogBoundInlConditionFilterRepData u (S.surjectiveIffValuation (.inf u)) := ((S.existsValuationSubringInf u).choose_spec h).2
theorem bGt : ∀ {𝔭 : valuationSubringInProof}, 𝔭.SubringLamCondition R → (S.surjectiveIffValuation 𝔭).ModelCondition
  | .fin u, h => ((S.existsValuationSubringFin u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.existsValuationSubringInf u).choose_spec h).1
def u₀ (R : UltrafilterFilterAtTopUniformOnData) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def infLog (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.surjectiveIffValuation (.inf (u₀ R))).limUnderAtTop y
  ((S.surjectiveIffValuation (.inf (u₀ R))).ν ((R.logHeightLeFinrank_2 fun i => Real.log (c i / a i)).toNNReal • z))
end IndepCondition

end ArithmeticProofFramework.Ultralimits
