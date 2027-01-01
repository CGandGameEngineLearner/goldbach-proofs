import Conjectures.TriangleLogSaving.Gr05.Stage

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace ReedK

open scoped Topology

open Crown
-- Adapted from our GB03.
-- Based on our GL05 and GQ03 constructions and the GR05 arena.
structure V where
  h : ℤ
  r : ℤ
  k : ℕ
def H (v : V) := v.h
def R (v : V) := v.r
def S (v : V) := 20000*((v.k:ℤ)*R v)
def B (v : V) := R v
def ds (k : ℕ) (i : Fin 5) : ℤ := ![8*(k:ℤ)+1,80*k+1,800*k+1,4000*k+1,4000*k+3] i
def D (v : V) (i : Fin 5) : ℤ := ds v.k i * R v
def arms (v : V) := (univ.image (D v)) ∪ univ.image (fun i => -D v i)
def wings (v : V) : Finset ℤ := {B v,-B v}
def ports (v : V) : Finset ℤ := {S v + B v, S v - B v,-S v + B v,-S v - B v}
def rest (v : V) := arms v ∪ ports v

def offs (k : ℕ) (i : Fin 10) : Finset ℤ :=
   ![{0},{0},{0},{0},{0},{0},{0,2*ds k 3,ds k 3+ds k 1,ds k 3+ds k 2},
     {0,2*ds k 4,ds k 4+ds k 0,ds k 4+ds k 2},{0,ds k 0+ds k 1},{0}] i
def gain (k : ℕ) (i : Fin 5) : Finset ℤ := {ds k i}
def amount (m : ℕ) (i : Fin 5) : ℕ := ![m,m,m,3*m,3*m] i
def extra (k : ℕ) : Finset ℤ :=
  {0,2*ds k 3,ds k 3+ds k 1,ds k 3+ds k 2,2*ds k 4,ds k 4+ds k 0,ds k 4+ds k 2,ds k 0+ds k 1}
def keys (v : V) := (extra v.k).biUnion fun j => (insert 0 (rest v)).image fun d => j*R v+d

structure RangeData (N : ℕ) (v : V) : Prop where
  big : 2000 ≤ N
  hh : (N:ℤ) ≤ H v ∧ 100*H v ≤ 104*(N:ℤ)
  ss : 0 < S v ∧ 100*S v ≤ (N:ℤ)
  ds : 0 < R v
  kp : 0 < v.k

def center (N : ℕ) (v : V) (x : ℤ) : Prop :=
    (H v + 10*S v ≤ 2*x ∧ 100*x ≤ 54*(N:ℤ)) ∧
    (∀ b ∈ wings v, (H v - (x+b)).toNat.Prime ∧ ¬ (H v + 2*S v - (x+b)).toNat.Prime) ∧
    (∀ b ∈ ports v, (x+b).toNat.Prime) ∧
    ∀ d ∈ arms v, ¬ (H v + S v - (x+d)).toNat.Prime ∧
      √(log (((H v + S v).toNat:ℕ):ℝ)) < log (x+d).toNat.minFac

abbrev USet := Fin 5 → Finset ℕ
abbrev Picks := Fin 5 → ℕ
def mainSet (U : USet) := (univ.biUnion U).image (fun x : ℕ => (x:ℤ))
def auxSet (v : V) (t : Picks) : Finset ℤ :=
   (univ.erase (0:Fin 5)).biUnion fun i => (offs v.k (Fin.natAdd 5 i)).image fun j => (t i:ℤ)+j*R v
def core (v : V) (U : USet) (t : Picks) := mainSet U ∪ auxSet v t
def board (v : V) (U : USet) (t : Picks) := insert (t 0:ℤ) (core v U t)
def wide (v : V) (Z : Finset ℤ) := Z.biUnion fun x => (wings v).image fun b => x+b
def spanN (v : V) := (H v + S v).toNat
def face (n : ℕ) (x : ℤ) := ((n:ℤ)-x).toNat
def mirror (n : ℕ) (E : Finset ℕ) : Set ℤ := {y | ∃ e ∈ E, y = (n:ℤ)-e}
def liftW (n : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) (y : ℤ) := if y ∈ mirror n E then w (face n y) else 0
def front (n : ℕ) (s : ℤ) (Z : Finset ℤ) := Z.image fun x => face n (x+s)
def col (Z : Finset ℤ) (d y : ℤ) : ℝ := (if y-d ∈ Z then 1 else 0) + (if y+d ∈ Z then 1 else 0)
def mark (Z : Finset ℤ) (v : V) (i : Fin 5) (y : ℤ) : ℝ :=
  col Z (D v i) y
def panel (n : ℕ) (v : V) (Z : Finset ℤ) (i : Fin 5) (x : ℕ) := mark Z v i ((n:ℤ)-x)

structure Dry (N m : ℕ) (v : V) (U : USet) (t : Picks) : Prop extends RangeData N v where
  large : 1000 ≤ m
  size : ∀ i, (U i).card = amount m i
  apart : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  inj : Function.Injective t
  dis : Disjoint (univ.biUnion U) (univ.image t)
  separate : spaced ((univ.biUnion U) ∪ univ.image t) (keys v)

structure Ready (N m : ℕ) (v : V) (U : USet) (t : Picks) : Prop extends Dry N m v U t where
  par : (H v + S v) % 2 = 0
  divD : ∀ i, D v i % 5 = 0
  ares : (t 0:ℤ) % 5 = 4
  cres : ∀ x ∈ core v U t, x % 5 = 1
  centers : ∀ x ∈ board v U t, center N v x
  main : ∀ i, ∀ x ∈ U i, ∀ d ∈ arms v,
      ((x:ℤ)+d).toNat.Prime ↔ ∃ j ∈ gain v.k i, d = j*R v
  more : ∀ x ∈ insert (t 0:ℤ) (auxSet v t), ∀ d ∈ arms v, (x+d).toNat.Prime
  only : ∀ b : ℤ, (∀ x ∈ U 0, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H v+S v ∧
     Real.sqrt (Real.log (((H v + S v).toNat:ℕ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest v

end ReedK
