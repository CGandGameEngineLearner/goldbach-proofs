import Conjectures.TriangleLogSaving.Oh04.WideBits
import Conjectures.Cuts.Refute49d428871f026481babf6370.Old

namespace RH.Search
open Finset OE OI OI.Search
def eligibleId (j : ℕ) : Bool :=
  decide (j ∈ keep) && decide (pop (B j) ≤ 29)

def allowed (t : Triple) : Bool :=
  let a := B t.1
  let b := B t.2.1
  let c := B t.2.2
  eligibleId t.1 && eligibleId t.2.1 && eligibleId t.2.2 &&
  priv a b c && priv b c a && priv c a b


def posBranch (t : Triple) (u v : ℕ) : List State :=
  if allowed t && hit (u &&& source t) then
    [(u,v ||| (world ^^^ B t.1)), (u,v ||| (world ^^^ B t.2.1)),
     (u,v ||| (world ^^^ B t.2.2))] ++
    (choices t).map fun h => (u ||| h,v)
  else []

def negBranch (t : Triple) (u v : ℕ) : List State :=
  if allowed t && hit (v &&& source t) && hit (u &&& exterior t) then
    (choices t).map fun h => (u,v ||| h)
  else []

/- An instruction either applies a necessary condition to the selected
side or its complement, or makes a binary split on a single point. -/
def branches (R : Rules) (op u v : ℕ) : List State :=
  if op < 512 then posBranch (R op) u v
  else if op < 1024 then negBranch (R (op-512)) u v
  else [(u ||| 2^(op-1024),v),(u,v ||| 2^(op-1024))]

/- A zero program counter denotes failure. A positive counter is the
next unread instruction. A leaf can close on a parity discrepancy
if every point tested by that parity has already been assigned. -/
def run (R : Rules) (instr : ℕ → ℕ) (accept : ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, pc, u, v =>
    if pc = 0 then 0
    else if hit (u &&& v) || decide (85 < pop u) then pc
    else
      let op := instr pc
      if op < 1195 then
        let l := branches R op u v
        if l.isEmpty then 0
        else l.foldl (fun j s => run R instr accept n j s.1 s.2) (pc+1)
      else if accept op u v then pc+1 else 0

end RH.Search
