import Conjectures.TriangleLogSaving.Oe03.HiMove

namespace O3.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


def brief := ss.filter near

def matchTwo (a b : Atom) : Bool :=
  decide (a.t < b.t) && a.y != b.y && close a b && agrees a b

def matchThree (a b c : Atom) : Bool :=
  c.y != a.y && c.y != b.y && decide (pop (err a ||| err b ||| err c) ≤ 81) &&
  agrees a c && agrees b c

def noThree : Bool := brief.all fun a =>
  brief.all fun b => !matchTwo a b || brief.all fun c => !matchThree a b c

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 40000 in
lemma no_three : noThree = true := by decide +kernel

end O3.Hi
