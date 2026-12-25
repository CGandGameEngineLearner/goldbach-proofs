module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.SubmoduleCompletion

@[expose] public section

namespace hPowIdentity_7
open Finset MulUnusedSectionVarsTheory
open Classical
noncomputable section

def minMax_3 {α : Type} [LinearOrder α] {u : ℕ} (l : zMod u × Fin u) (it : zMod u → α) (p : zMod u) : α :=
  if p l.2 = 0 then min (it p) (it (p + l.1)) else max (it p) (it (p + l.1))
def ValuationSubringEquivPermToLexData {α β : Type} [LinearOrder α] {u : ℕ} (key : α → β) :
    List (zMod u × Fin u) → (zMod u → α) → Prop
  | [], _ => True
  | l :: leCiSupBddAboveRangeLe, it => (∀ p, key (it p) = key (it (p + l.1)) → it p = it (p + l.1)) ∧
      ValuationSubringEquivPermToLexData key leCiSupBddAboveRangeLe (minMax_3 l it)
def LinearOrderKeyCondition : Prop := ∀ u, ∃ ly : List (zMod u × Fin u), ly.length ≤ (u + 1) ^ 2 ∧
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (key : α → β), Monotone key →
    ∀ it : zMod u → α, ValuationSubringEquivPermToLexData key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q

end
end hPowIdentity_7
