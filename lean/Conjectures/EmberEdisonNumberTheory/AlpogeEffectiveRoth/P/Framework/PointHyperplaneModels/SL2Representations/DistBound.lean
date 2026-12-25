module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.DistCondition

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem zModEqOnePoint : onePointEmbedding (K := K) p (0 : ZMod p) = (0 : K) := congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem evalIdentity_34 : onePointEmbedding (K := K) p (1 : ZMod p) = (1 : K) := congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
omit [CharP K p] [IsAlgClosed K] in
theorem onePointIdentity_4 : onePointEmbedding (K := K) p OnePoint.infty = OnePoint.infty := rfl

variable {L : OnePoint K → OneCoordFiltration M}

open Classical in
theorem onePointEqPow (hL : OnePointTopPlaceData p L) (e : ℕ) :
    frobeniusLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} (fun v => (p : ℝ≥0) ^ e • L v) (1 : K) =
      (p : ℝ≥0) ^ e • L (1 : K) := by
  have nodes : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
      Finset (OnePoint (ZMod p))).map (onePointEmbedding p) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton, zModEqOnePoint, evalIdentity_34, onePointIdentity_4]
  have h := powIdentity_16 p L (onePointEmbedding p (1 : ZMod p))
    {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} e
  rwa [(inftyMapPow p e _).1, nodes, hL.placeInProof, evalIdentity_34] at h

theorem distBound_21 (hL : OnePointTopPlaceData p L) (e : ℕ) (T : ComplIsComplStepRevData M) : dist (T.valuationLePow_3.saturatedFiltration.fiber (1, 1)) ((p : ℝ≥0) ^ e • L (1 : K)) ≤
    dist T.x₀ ((p : ℝ≥0) ^ e • L (0 : K)) + dist T.x₁ ((p : ℝ≥0) ^ e • L (1 : K)) +
      dist T.x' ((p : ℝ≥0) ^ e • L OnePoint.infty) := by
  classical
  let z : OnePoint K → OneCoordFiltration M := fun v => v.elim T.x' fun a => if a = 0 then T.x₀ else T.x₁
  have fib : frobeniusLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} z (1 : K) =
      T.valuationLePow_3.saturatedFiltration.fiber (1, 1) := by
    refine singleLeSumZeroLeEq p _ z _ T.valuationLePow_3 ![(0 : K), OnePoint.infty, (1 : K)] (fun v => ?_) (fun v => ?_) fun v => ?_
    · simp
      tauto
    · fin_cases v <;> simp [Data.natDegreeNeEval, ComplIsComplStepRevData.valuationLePow_3, ComplIsComplStepRevData.rangeBound, homogeneousCoords]
    · fin_cases v <;> simp [ComplIsComplStepRevData.valuationLePow_3, z]
  rw [← fib]
  conv_lhs => rw [← onePointEqPow p hL e]
  refine (distBound_8 p _ _ _ _).trans_eq ?_
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp), add_assoc]
  simp [z]

end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
