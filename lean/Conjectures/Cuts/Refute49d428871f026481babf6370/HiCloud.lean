import Conjectures.TriangleLogSaving.Oe03.HiCommon

namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S : Finset ℕ}

abbrev Entry := List ℕ × Atom

def pick (a b : Atom) : Bool := decide (b.t < a.t ^^^ b.t) && agrees a b
def cloud (a : Atom) : List Entry :=
  (triples 0).flatMap fun l => ((cells l).filter (pick a)).map fun b => (l,b)
def nodes (a : Atom) : List Atom := (cloud a).map Prod.snd

def blockMask (k : ℕ) := 65535 <<< (16*k)
def sectionOf (a : Atom) (k : ℕ) :=
  (nodes a).filter fun b => b.y &&& blockMask k != 0
def incident (a : Atom) (i : ℕ) :=
  (sectionOf a (i/16)).filter fun b => b.y.testBit i
def around (a : Atom) (e : Entry) :=
  if e.1.length ≤ 2 then nodes a else e.1.flatMap (incident a)

def link (a b c : Atom) : Bool :=
  b.y != c.y && agrees b c && agrees (plus a b) c
def neighbors (a : Atom) (e : Entry) := (around a e).filter (link a e.2)

def clear (a b c d : Atom) : Bool :=
  d.y == c.y || d.y == b.y || d.y == (b.y ^^^ c.y) ||
  !enters a b c d || decide (6 < count (b.y ||| c.y ||| d.y))

def lineOK (a : Atom) : Bool :=
  (cloud a).all fun e =>
    (neighbors a e).all fun c => (neighbors a e).all (clear a e.2 c)

def linePart (n : ℕ) : Bool := ((zs.drop n).take 1).all lineOK

end RH.Hi

