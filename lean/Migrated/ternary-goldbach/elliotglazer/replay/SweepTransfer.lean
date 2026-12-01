import SweepNat
import StripCover

open GoldbachBoxes
namespace GoldbachSweep

def Row.box (r : Row) : Box := ⟨r.q0,r.q1,r.lo,r.hi,r.radius,r.width⟩
def Span.slice (s : Span) : Slice := ⟨s.last,s.height,s.chain⟩

theorem chain_transfer {rs : Array Row} {a b t v : ℕ} (xs : List Nat) (hc : chain rs a b t v xs=true) :
    checkChain (rs.map Row.box) a b t v xs=true := by
  induction xs generalizing v with
  | nil => exact hc
  | cons i xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp hc
    have facts := of_decide_eq_true head
    have hi : i<rs.size := facts.1
    have hM : i<(rs.map Row.box).size := by simpa using hi
    have eqn : (rs.map Row.box)[i]! = (rs[i]!).box := by simp [getElem!_pos,hi,hM]
    simp only [checkChain,eqn,Array.size_map,Row.box,Bool.and_eq_true_iff]
    exact ⟨head,ih tail⟩

theorem spans_transfer {rs : Array Row} {Q c a : ℕ} (ss : List Span) (hc : spans rs Q c a ss=true) :
    checkSlices (rs.map Row.box) Q c a (ss.map Span.slice)=true := by
  induction ss generalizing a with
  | nil => exact hc
  | cons s ss ih =>
    obtain ⟨left,tail⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨head,hch⟩ := Bool.and_eq_true_iff.mp left
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨head,chain_transfer _ hch⟩,ih tail⟩

#print axioms spans_transfer
end GoldbachSweep
