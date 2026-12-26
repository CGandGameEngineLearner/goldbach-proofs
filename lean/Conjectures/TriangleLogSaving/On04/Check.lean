import Conjectures.TriangleLogSaving.On04.Keys

namespace ON04
open Finset OA07Frame OF02Frame OF05 OF04 OO02
open scoped Classical
noncomputable section

def sees (t : Bool) (x : ℕ) (L : List ℕ) : Bool := x &&& joint t L == 0

def witness (t : Bool) (k x y : ℕ) (L : List ℕ) :=
  decide (0 < L.length ∧ L.length ≤ k ∧ x ∉ L ∧ y ∉ L) && (sees t x L != sees t y L)

def same (t : Bool) (k x y : ℕ) :=
  decide (k ≤ 2) &&
  ((vals t).all fun a => sees t x [a] == sees t y [a]) &&
  (k != 2 || (vals t).all fun a => (vals t).all fun b => sees t x [a,b] == sees t y [a,b])

def certify (t : Bool) (k x y : ℕ) :=
  if key t k x = key t k y then x == y || same t k x y
  else (probes t).any (witness t k x y)

def pairsOK (t : Bool) (k : ℕ) := (vals t).all fun x => (vals t).all fun y => certify t k x y

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma probe_data (t : Bool) :
    ((probes t).all fun L => L.all (vals t).contains) = true := by cases t <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 260000000 in
lemma depthOne (t : Bool) : pairsOK t 1 = true := by cases t <;> decide +kernel

end
end ON04
