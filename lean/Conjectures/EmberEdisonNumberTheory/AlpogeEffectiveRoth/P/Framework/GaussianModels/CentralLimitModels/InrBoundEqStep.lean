module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.AevalEqRange

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PowerInvariantGaussianModel
variable (Z : PowerInvariantGaussianModel)

theorem withLpIdentity {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration)
    (hx' : x'.IsFinitelySupportedFiltration) (ϑ : ℝ) : Z.Δ ℓ (FilteredColumnSystem.twoColumnTest x x' ϑ) = Z.J (FilteredColumnSystem.twoColumnTest x x' ϑ) := by
  rcases le_total 0 ϑ with hValuePos_4 | hValuePos_4
  · exact AntitoneIoiTheory.hxModelEq Z hℓ R hx hx' hValuePos_4
  · rw [AntitoneIoiTheory.addIdentity_245 (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hx hx', AntitoneIoiTheory.addIdentity_245 Z.model.columnFunctionalAxioms hx hx',
      AntitoneIoiTheory.hxModelEq Z hℓ R hx' hx (neg_nonneg.2 hValuePos_4)]
theorem hxModel {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)) : ValuationBoundCondition PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc => (Z.withLpIdentity hℓ R hx hx' ϑ).trans (Z.model.pair I x x' ϑ hx hx' hc)
theorem inrBoundEqStep {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → PartitionPath MixedAlphabetIndex) (b : κ → ℝ) (hx : ∀ i, (x i).IsFinitelySupportedFiltration) :
    R.T.localRank (R.T.inrBound (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x i) (b i))) =
      FiniteMassSubmoduleSystem.rank (columnSpan v fun i => (Z.F (x i)).step (b i)) := by
  simpa only [AntitoneIoiTheory.inrBoundSubmoduleSystem, AntitoneIoiTheory.stepInProof_6, zero_add, submoduleSystemIdentity_5] using AntitoneIoiTheory.stepIdentity_46 Z hℓ R (Z.hxModel hℓ R) v hx b

end PowerInvariantGaussianModel

end ArithmeticProofFramework
