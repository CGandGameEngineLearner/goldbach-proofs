module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOneCompat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.IsSaturated

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
namespace PointHyperplaneModel
variable [IsAlgClosed K] (hM : M.mass = 1) {X G L P R T T' W : PointHyperplaneModel a}
include hM
theorem starEqSetoid (hL : L.IsStarExtremal) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0} (hT : Le T (C • L))
    (hT' : Le T' (C • L)) (hc : Compatible T T') (h0 : pairing T T' = 0) (hW : IsBoxSum (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : IsBoxSum ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (onePointEmbedding p s) = T.pointFiltration s ⊞₂ T'.pointFiltration s :=
  CosSinDistCondition.starEqSetoid hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem downActSmul (hR : R.IsStarExtremal) (hP : P.IsStarExtremal) (h : Compatible P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : PointHyperplaneModel a, IsBoxSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ ExpSymCondition Y Q ∧
      Compatible P Q ∧ Compatible R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R :=
  CosSinDistCondition.downActSmul hM hR hP h sat hθ hle
end PointHyperplaneModel

end ArithmeticProofFramework.ResidueGeometry
