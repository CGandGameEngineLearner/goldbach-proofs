import Conjectures.TriangleLogSaving.Oe03.HiSphere
import Conjectures.TriangleLogSaving.Oe03.HiQData

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

def spans (a b c : ℕ) : Finset ℕ :=
  {0,a,b,a ^^^ b,c,a ^^^ c,b ^^^ c,(a ^^^ b) ^^^ c}

def clique (a b : Atom) : Bool :=
  decide (a.t < b.t) && a.y != b.y && agrees a b

def edge (a b c : Atom) : Bool :=
  decide (b.t < c.t) && b.y != c.y && (a.y ^^^ b.y) != c.y &&
    agrees b c && agrees (plus a b) c

def slots (u : ℕ) := (List.range 175).filter fun i => u.testBit i
def fewRows (u : ℕ) : List (List ℕ) :=
  if count u = 6 then
    (slots u).sublists.filter fun l => fold O3.Hi.code l == 0
  else
    (triples 0).filter fun l => decide (pop (u ||| mask l) ≤ 6)

def enough (a b c : Atom) : Bool :=
  let u := a.y ||| b.y ||| c.y
  (fewRows u).all fun l =>
    (cells l).all fun d => !enters a b c d || decide (d.t ∈ spans a.t b.t c.t)

def fourthOK (a : Atom) : Bool :=
  let near := ss.filter (clique a)
  near.all fun b => near.all fun c => !edge a b c || enough a b c

def fourthPart (n : ℕ) : Bool := ((ss.drop n).take 12).all fourthOK

end RH.Hi

