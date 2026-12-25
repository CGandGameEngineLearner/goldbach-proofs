module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime]
theorem powNeZero_3 (j : ℕ) : ((p : ℝ≥0) ^ j)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
def supportMonomial_3 {n n' : M.F} (h : L2Filtration.IsOpposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) : BinaryForms.TopIntSmulSubData M :=
  (cellIff h (powNeZero_3 p j) θ (ϱ * p ^ j)).choose
def iteratedPreimage (e : BinaryForms.TopIntSmulSubData M) (m : ℤ) : M.Sub Unit := e.z.step m ⊓ e.z'.step (-m)
structure SupportMonomialComapBoundStepStep (e c : BinaryForms.TopIntSmulSubData M) (cs : ℤ → BinaryForms.TopIntSmulSubData M) : Prop where
  comapBound : L2Filtration.PairingsCancelOnSteps e.z e.z' c.z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' c.z'
  eq : ∀ m t, c.z.step t ⊓ iteratedPreimage e m = (cs m).z.step t ⊓ iteratedPreimage e m ∧
    c.z'.step t ⊓ iteratedPreimage e m = (cs m).z'.step t ⊓ iteratedPreimage e m
structure ComapBoundStepData (α α' β β' : M.F) : Prop where
  hValueEqZero_2 : L2Filtration.IsOpposite α α'
  stepInProof_3 : L2Filtration.IsOpposite β β'
  comapBound : L2Filtration.PairingsCancelOnSteps α α' β ∧ L2Filtration.PairingsCancelOnSteps α α' β'

end ArithmeticProofFramework.ResidueGeometry
