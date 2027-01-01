import Conjectures.TriangleLogSaving.Gr05.Stage

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TideB

open scoped Topology

open Crown
-- Based on our GL05 and GQ03 constructions and the GR05 arena.
abbrev V := Fin 2 → ℤ
def H (v : V) := v 0
def R (v : V) := v 1
def S (v : V) := 10000*R v
def B (v : V) := 100*R v
def D (v : V) (i : Fin 5) : ℤ := ![0,R v,10*R v,1000*R v,1200*R v] i
def arms (v : V) := (univ.image (D v)) ∪ univ.image (fun i => -D v i)
def wings (v : V) : Finset ℤ := {B v,-B v}
def ports (v : V) : Finset ℤ := {S v + B v, S v - B v,-S v + B v,-S v - B v}
def rest (v : V) := arms v ∪ ports v

def offs (i : Fin 9) : Finset ℤ :=
   ![{0},{0},{0},{0},{0},{0,2000,1001,1010},{0,2400,1200,1210},{0,1},{0}] i
def gain (i : Fin 4) : Finset ℤ :=
   ![{0,1000},{1,1000},{10,1000},{1200,1000}] i
def amount (m : ℕ) (i : Fin 4) : ℕ := ![m+12,m,m,6*m] i
def extra : Finset ℤ := {0,2000,1001,1010,2400,1200,1210,1}
def keys (v : V) := extra.biUnion fun j => (rest v).image fun d => j*R v+d

structure RangeData (N : ℕ) (v : V) : Prop where
  big : 2000 ≤ N
  hh : (N:ℤ) ≤ H v ∧ 100*H v ≤ 104*(N:ℤ)
  ss : 0 < S v ∧ 100*S v ≤ (N:ℤ)
  ds : 0 < R v

def center (N : ℕ) (v : V) (x : ℤ) : Prop :=
    (H v + 10*S v ≤ 2*x ∧ 100*x ≤ 54*(N:ℤ)) ∧
    (∀ b ∈ wings v, (H v - (x+b)).toNat.Prime ∧ ¬ (H v + 2*S v - (x+b)).toNat.Prime) ∧
    (∀ b ∈ ports v, (x+b).toNat.Prime) ∧
    ∀ d ∈ arms v, ¬ (H v + S v - (x+d)).toNat.Prime ∧
      √(log (((H v + S v).toNat:ℕ):ℝ)) < log (x+d).toNat.minFac

abbrev USet := Fin 4 → Finset ℕ
abbrev Picks := Fin 5 → ℕ
def mainSet (U : USet) := (univ.biUnion U).image (fun x : ℕ => (x:ℤ))
def auxSet (v : V) (t : Picks) : Finset ℤ :=
   (univ.erase (0:Fin 5)).biUnion fun i => (offs (Fin.natAdd 4 i)).image fun j => (t i:ℤ)+j*R v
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
  if i = 0 then (if y ∈ Z then 1 else 0) else col Z (D v i) y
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
      ((x:ℤ)+d).toNat.Prime ↔ ∃ j ∈ gain i, d = j*R v
  more : ∀ x ∈ insert (t 0:ℤ) (auxSet v t), ∀ d ∈ arms v, (x+d).toNat.Prime
  only : ∀ b : ℤ, (∀ x ∈ U 0, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H v+S v ∧
     Real.sqrt (Real.log (((H v + S v).toNat:ℕ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest v

end TideB
