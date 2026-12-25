module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanGtIndicatorIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.FiltrationSystems.IntegralEqIndicatorIdentity

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry RadialMetricAction
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]

private theorem varGaussianReal {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {c : ℝ≥0} (h : y.rankMeasure = gaussianReal 0 c) :
    SubMatrixLowRelEqCases y := by
  have var : ∫ a, a ^ 2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [SubMatrixLowRelEqCases, L2Filtration.powEqIntegral, h, var, Real.toNNReal_coe]

theorem spanGtIndicatorIdentity_2 (D : PrimeDigitModel W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p}
    (hE : IsUniformLocal fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsBoundedWeight p (γ α)) :
    SubMatrixLowRelEqCases (boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)) := by
  have arithmeticOrder : IsProbabilityMeasure (D.boundedDegreeMembership γ E).rankMeasure :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((L2Filtration.rankMeasure_univ _).trans W.mass)⟩
  exact varGaussianReal (y := D.boundedDegreeMembership γ E) (gaussianRealIdentity_6
    (c := ⟨∑ α, radius (D.weightedFiltration (γ α) (E α)) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((L2Filtration.memLpInProof _).integrable one_le_two) fun _ _ _ h => integralEqIndicatorIdentity D hγ hE hp h)

end ArithmeticProofFramework.PrimePowerModules
