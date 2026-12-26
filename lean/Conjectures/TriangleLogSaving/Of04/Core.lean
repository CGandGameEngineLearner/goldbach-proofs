import Conjectures.TriangleLogSaving.Of05.Count

namespace OF04
open Finset OA07Frame OF02Frame OF05
abbrev Edge := ℕ × ℕ

def allow (t : Bool) (c : Edge) : Bool :=
  eligible c.1 c.2 && okPosPair c.1 c.2 && (t || c != (88,92))

def candidates (t : Bool) : List Edge :=
  (List.range 171).flatMap fun a =>
    ((List.range 171).filter fun b => allow t (a,b)).map fun b => (a,b)

def apart (c d : Edge) : Bool :=
  c.1 != d.1 && c.1 != d.2 && c.2 != d.1 && c.2 != d.2

def flat (p : Pattern) (c : Edge) : Bool := p.d c.1 + p.d c.2 == 0

def contained (p : Pattern) (c : Edge) : Bool :=
  p.flips.any fun i => (rb i).testBit c.1 && (rb i).testBit c.2 &&
    (rows i).any fun x => x != c.1 && x != c.2

def miss (t : Bool) (p : Pattern) (c : Edge) : Bool :=
  flat p c || !(blocks p c.1 c.2 || (t && contained p c))

-- For two different subpairs of row 105 through 141, row 11 forces a contradiction.
def special (p : Pattern) (c : Edge) : Bool :=
  !flat p c && p.flips.contains 105 && p.flips.contains 11 && p.d 81 != 0 &&
  (c.1 == 141 || c.2 == 141) && (rb 105).testBit c.1 && (rb 105).testBit c.2

structure Book where
  soft : List Edge
  masses : List ℕ

def fits (m : ℕ) (c : Edge) : Bool :=
  2 * (getS20 m c.1 + getS20 m c.2) == total (getS20 m)

def correct (t : Bool) (p : Pattern) (m : ℕ) : Bool :=
  let f := getS20 m
  (List.range 171).all (fun x => decide (|p.d x| ≤ f x)) &&
  decide (3 ≤ ((List.range 171).filter fun x => decide (|p.d x| < f x)).length) &&
  (!t || (List.range 171).all (fun x => decide (|p.d x| < f x))) &&
  p.flips.all (fun i => 2 * part f i == total f)

def soundBook (t : Bool) (p : Pattern) (b : Book) : Bool :=
  b.masses.all (correct t p) &&
  b.soft.all fun c =>
    b.masses.any (fun m => fits m c) &&
    b.soft.all fun d => apart c d || (special p c && special p d) ||
      b.masses.any (fun m => fits m c && fits m d)

def covers (t : Bool) (p : Pattern) (b : Book) : Bool :=
  (candidates t).all fun c => flat p c || !miss t p c || b.soft.contains c

def plenty (p : Pattern) : Bool :=
  decide (5 ≤ ((List.range 171).filter fun x => p.d x != 0).length)

end OF04
