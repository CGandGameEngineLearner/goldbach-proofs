module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MeasureIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MassSucc

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

theorem PrimeDigitModel.spanGtIndicatorIdentity (D : PrimeDigitModel W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsBoundedWeight p (γ α)) :
    IntegrableDoubleFactorialCondition (boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)) := D.massSucc hγ hE hp

end ArithmeticProofFramework.ResidueGeometry
