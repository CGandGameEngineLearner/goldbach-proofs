import Conjectures.TriangleLogSaving.Gq10.BCube

-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DenseQ

open scoped Topology


abbrev V := Fin 12 → ℤ
abbrev K := Fin 10 × Fin 10

def H (v : V) := v 0
def S (v : V) := v 1
def D (v : V) (i : Fin 4) : ℤ := ![0,v 2,v 3,v 4] i
def X (v : V) (j : Fin 7) := v ⟨j.val+5, by omega⟩
def groupOf (j : Fin 10) : Fin 7 := ![0,1,2,3,4,5,5,5,6,6] j
def extra (v : V) (j : Fin 10) : ℤ :=
  ![0,0,0,0,0,0,D v 1,D v 1+D v 2,0,2*D v 3] j
def row (v : V) (j : Fin 10) : ℤ := X v (groupOf j) + extra v j
def tag (v : V) (j : Fin 10) : ℤ :=
  ![S v,-S v,-H v,0,D v 1,D v 2,D v 3,-D v 1,-D v 2,-D v 3] j
def loc (v : V) (k : K) := extra v k.1 + tag v k.2
def test (k : K) (v : V) := if k.2 = 2 then H v - row v k.1 else row v k.1 + tag v k.2
def sharp (k : K) : Prop := k.2.val < 3 ∨ (k.1.val < 4 ∧ k.2.val = k.1.val+3)
def early (k : K) : Prop := k.2.val < 4
def chosen := univ.filter sharp
def towers (i : Fin 7) : Finset K := univ.filter fun k => groupOf k.1 = i
def charge (i : Fin 7) : ℕ := ![14,14,14,14,13,34,25] i

def arms (v : V) := (univ.image (D v)) ∪ univ.image (fun i => -D v i)
def rest (v : V) := insert (S v) (insert (-S v) (arms v))
def fs (v : V) (i : Fin 7) := (chosen.filter (fun k => groupOf k.1 = i)).image (loc v)
def gs (v : V) (i : Fin 7) := (towers i).image (loc v)

def scale : ℕ := 100000000000
def wheel : ℕ := ∏ p ∈ (300:ℕ).primesLE, p
def model (T : ℕ) : V :=
  let N := (scale:ℤ)*T
  let h := 20*N+6
  let s := (1000000000:ℤ)*T+6
  let b := (100000:ℤ)*T
  let x := 11*N
  let y := (5000000000:ℤ)*T
  ![h,s,b,10*b,100*b,x+373,x+y+373,x+2*y+373,x+3*y+373,x+4*y+353,x+5*y+373,x+6*y+373]

structure RangeData (N : ℕ) (v : V) : Prop where
  big : 1000 ≤ N
  hh : 199*(N:ℤ) ≤ 10*H v ∧ 10*H v ≤ 201*(N:ℤ)
  ss : 9*(N:ℤ) ≤ 1000*S v ∧ 1000*S v ≤ 11*(N:ℤ)
  ds : 0 < D v 1 ∧ 6*D v 1 < D v 2 ∧ 6*D v 2 < D v 3 ∧ 6*D v 3 < S v
  xx : ∀ i, 109*(N:ℤ) ≤ 10*X v i ∧ 10*X v i ≤ 114*(N:ℤ)
  sep : ∀ i j, i < j → X v i + 4*S v < X v j

def Init (v : V) : Prop :=
    (∀ j : K, ∀ p : ℕ, p.Prime → p ∣ wheel → ¬(p:ℤ) ∣ test j v) ∧
    (H v + S v) % 2 = 0 ∧ (∀ i, D v i % 5 = 0) ∧
    ∀ j : Fin 10, row v j % 5 = if j = 4 then 4 else 1

def NearBase (T : ℕ) (v : V) : Prop := ∀ i, |v i - model T i| ≤ 10000*(T:ℤ)
def ValidBase (T : ℕ) (v : V) : Prop := NearBase T v ∧ ∀ w : V, (∀ i, (wheel:ℤ) ∣ w i - v i) → Init w

end DenseQ
