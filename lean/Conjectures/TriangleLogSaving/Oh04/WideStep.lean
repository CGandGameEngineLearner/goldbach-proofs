import Conjectures.TriangleLogSaving.Oh04.Base
import Conjectures.TriangleLogSaving.Oe02.PopProof

namespace OI.Search
open Finset OE

abbrev Triple := ℕ × ℕ × ℕ
abbrev Rules := ℕ → Triple
abbrev State := ℕ × ℕ

def world : ℕ := 2^171 - 1
def hit (v : ℕ) : Bool := v % (2^171) != 0
def minus (u v : ℕ) := u &&& (world ^^^ v)

def eligibleId (j : ℕ) : Bool :=
  decide (j ∈ keep) && decide (pop (B j) ≤ 29)

def source (t : Triple) := B t.1 &&& B t.2.1 &&& B t.2.2

def exterior (t : Triple) := world ^^^ (B t.1 ||| B t.2.1 ||| B t.2.2)

def priv (a b c : ℕ) := hit (minus a (b ||| c))
def allowed (t : Triple) : Bool :=
  let a := B t.1
  let b := B t.2.1
  let c := B t.2.2
  eligibleId t.1 && eligibleId t.2.1 && eligibleId t.2.2 &&
  priv a b c && priv b c a && priv c a b

def arms (a b c : ℕ) : List ℕ :=
  if hit (minus (a &&& b) c) then []
  else [minus (a ||| b) c ||| (a &&& b)]

def choices (t : Triple) : List ℕ :=
  let a := B t.1
  let b := B t.2.1
  let c := B t.2.2
  [a,b,c] ++ arms b c a ++ arms c a b ++ arms a b c

def beyond (mode : Bool) (t : Triple) (u : ℕ) : Bool :=
  (mode && decide (t.1 ∈ P) && decide (t.2.1 ∈ P) && decide (t.2.2 ∈ P)) ||
  (hit (minus u (B t.1)) && hit (minus u (B t.2.1)) && hit (minus u (B t.2.2)))

def posBranch (mode : Bool) (t : Triple) (u v : ℕ) : List State :=
  if allowed t && hit (u &&& source t) && beyond mode t u then
    (choices t).map fun h => (u ||| h,v)
  else []

def negBranch (t : Triple) (u v : ℕ) : List State :=
  if allowed t && hit (v &&& source t) && hit (u &&& exterior t) then
    (choices t).map fun h => (u,v ||| h)
  else []

/- An instruction either applies a necessary condition to the selected
side or its complement, or makes a binary split on a single point. -/
def branches (mode : Bool) (R : Rules) (op u v : ℕ) : List State :=
  if op < 512 then posBranch mode (R op) u v
  else if op < 1024 then negBranch (R (op-512)) u v
  else [(u ||| 2^(op-1024),v),(u,v ||| 2^(op-1024))]

/- A zero program counter denotes failure. A positive counter is the
next unread instruction. Every leaf with a feasible assignment must
specify the entire set and pass the supplied predicate. -/
def run (mode : Bool) (R : Rules) (instr : ℕ → ℕ) (accept : ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, pc, u, v =>
    if pc = 0 then 0
    else if hit (u &&& v) || decide (85 < pop u) then pc
    else
      let op := instr pc
      if op < 1195 then
        let l := branches mode R op u v
        if l.isEmpty then 0
        else l.foldl (fun j s => run mode R instr accept n j s.1 s.2) (pc+1)
      else if ((u ||| v) == world) && accept u then pc+1 else 0

end OI.Search
