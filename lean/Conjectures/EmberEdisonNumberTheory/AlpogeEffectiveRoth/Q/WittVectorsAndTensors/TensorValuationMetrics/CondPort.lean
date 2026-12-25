module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.SumLeIsNonarchimedean
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.LinearOrderKeyCondition
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace hPowIdentity_7
open Finset MulUnusedSectionVarsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def equivPerm_3 {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) : Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma equivPermIdentity_3 {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    equivPerm_3 ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by simp [equivPerm_3]

def condPort {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H := cond b (port p.1) p.2

end
end hPowIdentity_7
