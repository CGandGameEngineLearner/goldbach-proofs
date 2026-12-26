import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.CutBase
namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)

def taken : Finset (Sym2 V) :=
  (univ.image fun y : C.Y => s((R.f y : V),(y : V))) ∪
  (univ.image fun y : C.Y => s((R.a y : V),(y : V))) ∪
  (univ.image fun y : C.Y => s((R.b y : V),(y : V)))

def H : Finset (Sym2 V) := G.edgeFinset \ R.taken
def Residual (u v : V) : Prop := s(u,v) ∈ R.H
def Relates (h : V → ZMod 3) (c : ZMod 3) : Prop :=
  ∀ u v, R.Residual u v → h u + h v = c
def Same (x z : C.X) : Prop :=
  ∀ (h : V → ZMod 3) (c : ZMod 3), R.Relates h c → h x = h z

end WAM.CutWitness.Reserved
