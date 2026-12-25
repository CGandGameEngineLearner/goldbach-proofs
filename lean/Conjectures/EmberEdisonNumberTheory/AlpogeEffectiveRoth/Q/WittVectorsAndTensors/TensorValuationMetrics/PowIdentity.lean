module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.AddCommMonoidEquivFinOfCardEq

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ : DerivationConstLinOrdCases K V → ℝ} {u v w : V}

lemma powIdentity_144 (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ (k : ℝ) := by simp

end MulUnusedSectionVarsTheory
