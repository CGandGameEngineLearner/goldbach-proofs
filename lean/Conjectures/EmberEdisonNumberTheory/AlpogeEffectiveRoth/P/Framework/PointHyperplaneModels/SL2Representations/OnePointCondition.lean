module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.WittLinearExtension.RandomPointCertificates.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

open Classical in
structure OnePointTopPlaceData (L : OnePoint K → OneCoordFiltration M) : Prop where
  topInProof : ∀ s s', s ≠ s' → L2Filtration.IsOpposite (L (onePointEmbedding p s)) (L (onePointEmbedding p s'))
  placeInProof : ∀ s, frobeniusLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L (onePointEmbedding p s) = L (onePointEmbedding p s)
def OnePointInftyCondition (L : OnePoint K → OneCoordFiltration M) (y : OneCoordFiltration M) : Prop :=
  L2Filtration.PairingsCancelOnSteps (L (0 : K)) (L (1 : K)) y ∧ L2Filtration.PairingsCancelOnSteps (L (0 : K)) (L OnePoint.infty) y ∧
    L2Filtration.PairingsCancelOnSteps (L (1 : K)) (L OnePoint.infty) y
def OnePointCondition_2 (L : OnePoint K → OneCoordFiltration M) : Prop := ∀ s a, (L (onePointEmbedding p s)).rankMeasure {a} = 0
end ArithmeticProofFramework.ResidueGeometry
