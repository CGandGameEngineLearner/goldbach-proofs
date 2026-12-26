import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.LabelBase
namespace WAM.CutWitness.Reserved
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {C : CutWitness G} {p : Option C.X}
  (R : C.Reserved p)
def equations (R : C.Reserved p) (A : Finset C.X) : Finset V :=
  (A.image Subtype.val) ∪
  ((univ.filter (fun x : C.X => p ≠ some x)).image (fun x => (C.m x : V))) ∪
  ((univ.filter (fun x : C.X => p = some x)).image Subtype.val)
def tests (R : C.Reserved p) (B : Finset C.X) : Finset V :=
  (B.filter (fun x => p ≠ some x)).image Subtype.val
def coeff (v : V) (i : R.H) : ZMod 3 := if v ∈ (i : Sym2 V) then 1 else 0
end WAM.CutWitness.Reserved
