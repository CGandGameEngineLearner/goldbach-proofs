import Conjectures.TriangleLogSaving.Oo02.Basic

namespace OO02
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical
noncomputable section

def together (p : Pattern) (e f : Item) : Bool :=
  e.1 == f.1 || !(apart e.1 f.1 || (special p e.1 && special p f.1))

-- If all remaining choices share a family, there is nothing more to split.
-- Otherwise consider the two cases, omitting or keeping the first cut.
def walk (p : Pattern) : ℕ → List Item → ℕ → Bool
  | 0,l,a => common l a != 0
  | _+1,[],a => a != 0
  | k+1,e::l,a => common (e::l) a != 0 ||
      (walk p k l a && walk p k (l.filter (together p e)) (a &&& e.2))

def soft (t : Bool) (p : Pattern) (e : Item) : Bool :=
  !flat p e.1 && miss t p e.1

def ordered (p : Pattern) (l : List Item) :=
  (l.filter fun e => special p e.1) ++ (l.filter fun e => !special p e.1)

lemma keep_order {e : Item} {l : List Item} (h : e ∈ l) (p : Pattern) : e ∈ ordered p l := by
  cases he : special p e.1 <;> simp [ordered,h,he]

def scan (t : Bool) (p : Pattern) : Bool :=
  let a := common ((items t).filter fun e => flat p e.1) (2^size t - 1)
  walk p 100 (ordered p ((items t).filter (soft t p))) a

set_option maxRecDepth 32768 in
set_option maxHeartbeats 240000000 in
lemma scanned (t : Bool) : patterns.all (scan t) = true := by
  cases t <;> decide +kernel

end
end OO02
