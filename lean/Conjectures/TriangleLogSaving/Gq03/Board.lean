import Conjectures.TriangleLogSaving.Gr05.Stage

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace StarAP

open scoped Topology

open Crown
-- Our GL06 board adapted to a single central column. GR05 supplies the arena and lag.
abbrev V := Fin 5 → ℤ
def H (v : V) := v 0
def S (v : V) := v 1
def D (v : V) (i : Fin 4) : ℤ := ![0,v 2,v 3,v 4] i
def extra (v : V) (j : Fin 10) : ℤ :=
  ![0,0,0,0,0,0,D v 1,D v 1+D v 2,0,2*D v 3] j
def arms (v : V) := (univ.image (D v)) ∪ univ.image (fun i => -D v i)
def rest (v : V) := insert (S v) (insert (-S v) (arms v))

structure RangeData (N : ℕ) (v : V) : Prop where
  big : 2000 ≤ N
  hh : (N:ℤ) ≤ H v ∧ 100*H v ≤ 103*(N:ℤ)
  ss : 0 < S v ∧ 100*S v ≤ (N:ℤ)
  ds : 0 < D v 1 ∧ 6*D v 1 < D v 2 ∧ 6*D v 2 < D v 3 ∧ 6*D v 3 < S v

def center (N : ℕ) (v : V) (x : ℤ) : Prop :=
    (H v + 10*S v ≤ 2*x ∧ 100*x ≤ 54*(N:ℤ)) ∧
    (¬ (H v + 2*S v - x).toNat.Prime) ∧
    (∀ d ∈ arms v, ¬ (H v + S v - (x+d)).toNat.Prime) ∧
    (H v - x).toNat.Prime ∧ (x + S v).toNat.Prime ∧ (x - S v).toNat.Prime ∧
    ∀ d ∈ arms v, (x+d).toNat.Prime

abbrev USet := Fin 4 → Finset ℕ
abbrev Picks := Fin 5 → ℕ
def mainSet (U : USet) := (univ.biUnion U).image (fun x : ℕ => (x:ℤ))
def auxSet (v : V) (t : Picks) : Finset ℤ :=
   {(t 1:ℤ), (t 1:ℤ)+D v 1, (t 2:ℤ)+D v 1, (t 2:ℤ)+(D v 1+D v 2),
    (t 3:ℤ), (t 3:ℤ)+(D v 1+D v 2), (t 4:ℤ), (t 4:ℤ)+2*D v 3}
def core (v : V) (U : USet) (t : Picks) := mainSet U ∪ auxSet v t
def board (v : V) (U : USet) (t : Picks) := insert (t 0:ℤ) (core v U t)
def keys (v : V) := univ.biUnion fun j : Fin 10 => (rest v).image fun d => extra v j+d
def spanN (v : V) := (H v + S v).toNat
def face (n : ℕ) (x : ℤ) := ((n:ℤ)-x).toNat
def mirror (n : ℕ) (E : Finset ℕ) : Set ℤ := {y | ∃ e ∈ E, y = (n:ℤ)-e}
def liftW (n : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) (y : ℤ) := if y ∈ mirror n E then w (face n y) else 0
def front (n : ℕ) (s : ℤ) (Z : Finset ℤ) := Z.image fun x => face n (x+s)
def col (Z : Finset ℤ) (d y : ℤ) : ℝ := (if y-d ∈ Z then 1 else 0) + (if y+d ∈ Z then 1 else 0)

def mark (Z : Finset ℤ) (v : V) (i : Fin 4) (y : ℤ) : ℝ :=
  if i = 0 then (if y ∈ Z then 1 else 0) else col Z (D v i) y
def panel (n : ℕ) (v : V) (Z : Finset ℤ) (i : Fin 4) (x : ℕ) := mark Z v i ((n:ℤ)-x)

structure Dry (N m : ℕ) (v : V) (U : USet) (t : Picks) : Prop extends RangeData N v where
  large : 1000 ≤ m
  size : ∀ i, (U i).card = m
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
  only : ∀ b : ℤ, (∀ x ∈ U 0, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H v+S v ∧
     Real.sqrt (Real.log ((H v + S v : ℤ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ rest v
end StarAP
