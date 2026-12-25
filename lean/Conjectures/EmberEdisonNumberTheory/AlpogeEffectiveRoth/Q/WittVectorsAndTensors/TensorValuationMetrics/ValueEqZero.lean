module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.PowIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.Matrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : DerivationConstLinOrdCases K V → ℝ} {u v w : V}

lemma valueEqZero_9 {p : Prop} (h : ¬ p) : (adjoinEqTop p : K) = 0 := by simp [h]

variable [DecidableEq ι]

end MulUnusedSectionVarsTheory
