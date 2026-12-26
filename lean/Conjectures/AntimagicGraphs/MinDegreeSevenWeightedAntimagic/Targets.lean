import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Tests
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.SignPlan

namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)
noncomputable section
def total (R : C.Reserved p) : ZMod 3 :=
  ∑ n ∈ Finset.Icc (3*C.Y.card+1) (3*C.Y.card+Fintype.card R.H), (n : ZMod 3)
def weight (w : V → ℤ) (adj : Bool) (v : V) : ZMod 3 :=
  ((w v + if adj then R.corr v else 0 : ℤ) : ZMod 3)
def initial (w : V → ℤ) (adj : Bool) (ξ : R.H → ZMod 3) (v : V) : ZMod 3 :=
  R.weight w adj v + ∑ i : R.H, R.coeff v i * ξ i

def Ready (w : V → ℤ) (A B : Finset C.X) : Prop :=
  ∃ (adj : Bool) (α : ZMod 3) (ξ : R.H → ZMod 3),
    (∑ i, ξ i) = R.total ∧
    (∀ x ∈ A, R.initial w adj ξ x = 0) ∧
    (∀ x ∈ B, R.initial w adj ξ x ≠ 0) ∧
    (∀ x, p ≠ some x → R.initial w adj ξ (C.m x) = 0) ∧
    (∀ x, p = some x → R.initial w adj ξ x = α ∧ α ≠ 0 ∧
      α ≠ R.total + ∑ y : C.Y, (w y : ZMod 3))
end
end WAM.CutWitness.Reserved
