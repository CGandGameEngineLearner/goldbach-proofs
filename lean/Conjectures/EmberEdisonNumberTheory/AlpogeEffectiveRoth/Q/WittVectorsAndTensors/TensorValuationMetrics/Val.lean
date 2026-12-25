module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.FinFunctionFinEquivComp
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.Unfold
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.CommProdSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.ValuationLeOne

@[expose] public section
set_option linter.unusedSectionVars false
namespace IntegralBoundCenCondition
class Val where
  K : Type
  [i1Impl : Field K]
  [i2Impl : Fintype K]
attribute [instance] Val.i1Impl Val.i2Impl
open Finset MulUnusedSectionVarsTheory Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm sumIdentity powStrictBound)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end IntegralBoundCenCondition
