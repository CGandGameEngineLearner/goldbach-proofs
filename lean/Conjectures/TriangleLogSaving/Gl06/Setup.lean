import Conjectures.TriangleLogSaving.Gl06.Proto
import Conjectures.TriangleLogSaving.Gr05.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology

open Crown

def scale : ℕ := 100000000000
def wheel : ℕ := ∏ p ∈ (300:ℕ).primesLE, p
def model (T : ℕ) : V :=
  let N := (scale:ℤ)*T
  let h := 20*N+6
  let s := (1000000000:ℤ)*T+6
  let b := (100000:ℤ)*T
  let x := 11*N
  let y := (5000000000:ℤ)*T
  ![h,s,b,10*b,100*b,1000*b,x+373,x+y+353,x+2*y+373,x+3*y+373,x+4*y+373,x+5*y+373]

structure RangeData (N : ℕ) (v : V) : Prop where
  big : 1000 ≤ N
  hh : 199*(N:ℤ) ≤ 10*H v ∧ 10*H v ≤ 201*(N:ℤ)
  ss : 9*(N:ℤ) ≤ 1000*S v ∧ 1000*S v ≤ 11*(N:ℤ)
  ds : 0 < D v 0 ∧ 6*D v 0 < D v 1 ∧ 6*D v 1 < D v 2 ∧ 6*D v 2 < D v 3 ∧ 6*D v 3 < S v
  xx : ∀ i, 109*(N:ℤ) ≤ 10*X v i ∧ 10*X v i ≤ 114*(N:ℤ)
  sep : ∀ i j, i < j → X v i + 4*S v < X v j

def off (v : V) (j : Fin 11) := if j = 2 then -H v else tag v j
def loc (v : V) (k : K) := extra v k.1 + off v k.2
def fs (v : V) (i : Fin 6) := (chosen.filter (fun k => groupOf k.1 = i)).image (loc v)
def gs (v : V) (i : Fin 6) := (univ.filter (fun k : K => groupOf k.1 = i)).image (loc v)
def charge (i : Fin 6) : ℕ := ![21,14,26,26,26,27] i

def okRow (N : ℕ) (v : V) (x : ℤ) (i : Fin 6) : Prop :=
  (∀ a ∈ gs v i, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ x+a) ∧
  (∀ a ∈ fs v i, (x+a).natAbs.Prime ∧ N ≤ (x+a).natAbs)

def arms (v : V) := (univ.image (D v)) ∪ univ.image (fun i => -D v i)
def rest (v : V) := insert (S v) (insert (-S v) (arms v))

end SpanG
