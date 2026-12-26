import Mathlib
import Conjectures.TriangleLogSaving.Ok01.Tables

namespace K
open Finset
open scoped Classical

def dbCap (u : Bool) (i : ℕ) : ℕ :=
  if u then (if i = 121 then 191 else 140) else (if i = 173 then 241 else 191)

def dbHit (u : Bool) (i : ℕ) (q : List ℕ) : Bool :=
  q.contains i && ((!u) || !(q.contains 173))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
theorem dbCheck (t u : Bool) :
    (List.range 176).all (fun i => decide (((pack t).filter (dbHit u i)).length ≤ dbCap u i)) = true := by
  cases t <;> cases u <;> decide +kernel
end K
