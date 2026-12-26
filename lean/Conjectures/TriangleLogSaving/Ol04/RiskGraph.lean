import Conjectures.TriangleLogSaving.Ol04.RiskBase
namespace OL.RiskData
open Finset

def meet (p q : ℕ) : Bool := (full &&& p &&& q) != 0

def sameSide (p q : ℕ) : Bool := meet p q || !meet (p ^^^ full) (q ^^^ full)

def compat (p q : ℕ) : Bool :=
  sameSide p q && sameSide (p ^^^ full) q && sameSide p (q ^^^ full)

def neigh : List ℕ := (List.range 175).filter fun j =>
  decide (j ∉ L) && compat (RR 21 134) (R j)

def along (i : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun j => decide (i < j) && compat (R i) (R j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem triangular :
    (neigh.all fun i =>
      let js := along i neigh
      js.all fun j => (along j js).isEmpty) = true := by decide +kernel

end OL.RiskData
