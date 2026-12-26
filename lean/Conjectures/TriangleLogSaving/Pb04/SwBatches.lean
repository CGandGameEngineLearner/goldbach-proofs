import Conjectures.TriangleLogSaving.Pb04.SwTree
import Conjectures.TriangleLogSaving.Pb04.SwGifts
namespace F.Switch.Dual
open Finset

def chunk (p : Plan) (lo n : ℕ) :=
  ((List.range' lo n).filter fun i => i != p.drop).all (part p)

set_option maxRecDepth 16384 in
theorem complete {p : Plan} (h0 : separated p [] = true)
    (b0 : chunk p 0 40 = true) (b1 : chunk p 40 78 = true)
    (b2 : chunk p 118 26 = true) (b3 : chunk p 144 21 = true)
    (b4 : chunk p 165 19 = true) :
    audit p 3 [] (domain p) = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨h0,?_⟩
  change (domain p).all (part p) = true
  have h : Run.pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++
      List.range' 144 21 ++ List.range' 165 19 := by decide +kernel
  unfold chunk at b0 b1 b2 b3 b4
  simp only [domain,h,List.filter_append,List.all_append,b0,b1,b2,b3,b4,Bool.and_self]

def checkV (p : Plan) (v : ℕ) :=
  decide (v ∈ letters) && Run.fits (blend p.m.a (given v).v).f

theorem finalize {p : Plan} (h1 : initial p.m = true) (h2 : p.group.all (checkV p) = true)
    (h3 : audit p 3 [] (domain p) = true) (he : p.donors = given)
    {v : ℕ} (hv : v ∈ p.group) : Sound p v := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h2 _ hv)
  refine ⟨h1,?_,?_,hv,h3⟩
  · rw [he]
    exact offers_ok (of_decide_eq_true ha)
  rw [he]
  exact hb

end F.Switch.Dual
