module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.ExistsSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.ExistsStab
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.RangeConditionGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.RangeBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.FibrePar

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem OnePointTopPlaceData.stepLePow {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) (j : ℕ) :
    ∃ S : SpecialLinearGroupSubalgebraEndOne M, (∀ y, OnePointInftyCondition L y → ∀ a, S.DerivationIntermediateFieldCondition (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.isWeightedHomogeneousIffFilter (onePointEmbedding p s)) (L (onePointEmbedding p s)) ≤ 3 / 2 * √M.mass / p ^ j :=
  OnePointFlagTheory.stepLePow p hL ha j

private theorem stepInProof_19 (S : SpecialLinearGroupSubalgebraEndOne M) : OnePointFlagTheory.OnePointFibreZModFibreData p S.isWeightedHomogeneousIffFilter {y | ∀ a, S.DerivationIntermediateFieldCondition (y.step a)} :=
  ⟨S.rangeConditionGt p, fun _ hy _ _ ne => have ne' := (onePointEmbedding p).injective.ne ne
    (S.valuationSub ne').iffStepAddComm.1 fun a => S.matrixIdentityStab (hy a) ne'⟩

private theorem oneLtOut {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (ha : OnePointCondition_2 p L) :
    OnePointFlagTheory.OnePointFibreZModFibreData p L {y | OnePointInftyCondition L y} := by
  refine .algebraMapIdentity_20 fun ε hε => ?_
  have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have lim := (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3 / 2 * √M.mass)
  obtain ⟨j, hj⟩ := (lim.eventually_le_const hε).exists
  obtain ⟨S, intermediateFieldAlgebraicNumbers, isOpenMemTarget⟩ := hL.stepLePow p ha j
  have hsubset : {y | OnePointInftyCondition L y} ⊆
      {y | ∀ a, S.DerivationIntermediateFieldCondition (y.step a)} :=
    fun {_} hy => intermediateFieldAlgebraicNumbers _ hy
  exact (((stepInProof_19 p S).mono hsubset).smulSmulMulInv j).approx fun s =>
    (isOpenMemTarget s).trans hj

private theorem hLMono (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) :
    OnePointFlagTheory.OnePointFibreZModFibreData p L {y | OnePointInftyCondition L y} := by
  refine .algebraMapIdentity_20 fun ε hε => ?_
  obtain ⟨M', φ, hφ, L', hL', ha, isOpenMemTarget, comapBoundZeroLeOneLe⟩ := hL.existsSub_4 p hM hε
  have hConeIdentity_16 : OnePointFlagTheory.OnePointFibreZModFibreData p L' (FiniteMassSubmoduleSystem.mapFiltration φ hφ '' {y | OnePointInftyCondition L y}) :=
    (oneLtOut p hL' ha).mono (Set.forall_mem_image.2 comapBoundZeroLeOneLe)
  exact (hConeIdentity_16.approx (L := fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (L v)) isOpenMemTarget).appOnePoint_2

theorem hLMonoFibreGt (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → OneCoordFiltration M) (hy : ∀ v ∈ C, OnePointInftyCondition L (y (onePointEmbedding p v))) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onePointEmbedding p v) = ω v) (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • L v ⊞₂ y v) (onePointEmbedding p s) =
      onePointZMod_7 C ω • L (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s) :=
  (hLMono p hM hL).fibre C y hy ω w hw s
end ArithmeticProofFramework.ResidueGeometry
