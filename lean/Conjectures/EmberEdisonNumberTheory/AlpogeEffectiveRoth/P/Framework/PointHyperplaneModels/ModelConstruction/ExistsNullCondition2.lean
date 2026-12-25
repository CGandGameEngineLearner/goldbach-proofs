module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.Approx
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.TowerConstants

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open PointHyperplaneModel
theorem SubDegLowFlagData.existsNullCondition_3 (O : FamIsClosedIInterData K (eventuallyFixingGL p)) (Q : SubDegLowFlagData O.a) (hQ : Q.AtTopHQCondition) :
    ∃ (O' : FamIsClosedIInterData K (eventuallyFixingGL p)) (d : ZModSubAppLeComapData O.a O'.a) (P : PointHyperplaneModel O'.a), (∀ v ≠ 0, P.F v = d.linearMapIff (Q.F v)) ∧
      ∀ G : PointHyperplaneModel O.a, Q.AtTopCondition_3 G → ∃ G' : PointHyperplaneModel O'.a, d.NullCondition G G' ∧ Compatible G' P :=
  Top.existsNullCondition_3 O Q hQ

end ArithmeticProofFramework.ResidueGeometry
