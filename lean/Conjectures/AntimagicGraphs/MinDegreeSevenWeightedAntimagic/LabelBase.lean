import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.Side
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.SignFlow

namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

def ctrl : Controls C.X C.Y := ⟨R.a, R.b, R.ab⟩

def corr (v : V) : ℤ :=
  if h : v ∈ C.X then (C.dj R.a R.b ⟨v,h⟩ : ℤ) - 2 * (C.dt R.f ⟨v,h⟩ : ℤ) else 0

def partialWeight (w : V → ℤ) (adj : Bool) (l : R.H → ℕ) (v : V) : ℤ :=
  (w v + if adj then R.corr v else 0) +
    ∑ i : R.H, if v ∈ (i : Sym2 V) then (l i : ℤ) else 0

def Conditions (w : V → ℤ) (adj : Bool) (l : R.H → ℕ) (s : C.Y → ZMod 3) : Prop :=
  let A := R.partialWeight w adj l
  let g := R.ctrl.score (fun x => (A x : ZMod 3)) s
  Set.BijOn l Set.univ (Set.Icc (3*C.Y.card+1) (3*C.Y.card+R.H.card)) ∧
  (∀ y, s y ≠ 0) ∧ (∀ x, g x ≠ 0) ∧
  (∀ x, p ≠ some x → (A (C.m x) : ZMod 3) = 0) ∧
  (∀ x, p = some x → g x ≠ (A (C.m x) : ZMod 3))

def Goal (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℤ) : Prop :=
  ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
    Function.Injective (fun v : V => w v + ∑ e ∈ G.incidenceFinset v, (f e : ℤ))

end WAM.CutWitness.Reserved
