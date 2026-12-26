import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Targets
namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

def Twin (x : C.X) : Prop :=
  R.ctrl.deg x = 0 ∧ p ≠ some x ∧
    ∃ y : C.X, y ≠ x ∧ R.Same x y ∧ R.ctrl.deg y = 0 ∧ p ≠ some y

def Slack (A B : Finset C.X) (v : V) : Prop :=
  (∃ x : C.X, ↑x = v ∧ ((x ∉ A ∧ x ∉ B ∧ p ≠ some x) ∨ R.Twin x)) ∨
  (∃ y : C.Y, ↑y = v ∧ y ∉ Set.range C.m)

def Demands (w : V → ℤ) (A B : Finset C.X) : Prop :=
  ∃ (adj : Bool) (α : ZMod 3) (z : V → ZMod 3),
    (∀ x ∈ A, z x = 0) ∧
    (∀ x ∈ B, z x ≠ 0) ∧
    (∀ x : C.X, z (C.m x) = 0 ∨ p = some x) ∧
    (∀ x, p = some x → z x = α ∧ α ≠ 0 ∧
      α ≠ R.total + ∑ y : C.Y, (w y : ZMod 3)) ∧
    ∀ (h : V → ZMod 3) (c : ZMod 3), R.Relates h c →
      (∀ v, R.Slack A B v → h v = 0) →
      (∑ v, h v * (z v - R.weight w adj v)) = c * R.total
end WAM.CutWitness.Reserved
