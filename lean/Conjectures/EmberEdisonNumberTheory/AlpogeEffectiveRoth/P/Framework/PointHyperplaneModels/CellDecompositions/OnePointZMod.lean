module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelConstruction.SigTail
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.IcoGe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
def onePointZMod_17 (v : FpSpace p) : OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => zMod_14 succSuccInjective v
  | (s : ZMod p) => e p 0 + s • zMod_14 succSuccInjective v
open Classical in
def univInvFun_2 (z : OnePoint (ZMod p) → M.F) : MonotoneCharZeroCondition p M :=
  submoduleInProof_34 p (Finset.univ.map (onePointEmbedding p)) fun v => z (Function.invFun (onePointEmbedding p) v)
def PointHyperplaneModel.topInProof_22 (X : PointHyperplaneModel a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : FpSpace p) : M.F :=
  (univInvFun_2 fun s => X.F (onePointZMod_17 v s)).subInProof_12 j (0 : K) (supportMonomial_3 p X.antipodal j θ ϱ)

end ArithmeticProofFramework.ResidueGeometry
