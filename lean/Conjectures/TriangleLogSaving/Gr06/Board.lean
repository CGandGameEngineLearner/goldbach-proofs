import Conjectures.TriangleLogSaving.Gr06.Setup
import Conjectures.TriangleLogSaving.Gr05.Stage

-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
-- Our GL06 board adapted to a single central column. GR05 supplies the arena and lag.
abbrev USet := Fin 4 → Finset ℕ
abbrev Picks := Fin 5 → ℕ
def mainSet (U : USet) := (univ.biUnion U).image (fun x : ℕ => (x:ℤ))
def auxSet (v : V) (t : Picks) : Finset ℤ :=
   {(t 1:ℤ), (t 1:ℤ)+D v 1, (t 2:ℤ)+D v 1, (t 2:ℤ)+(D v 1+D v 2),
    (t 3:ℤ), (t 3:ℤ)+(D v 1+D v 2), (t 4:ℤ), (t 4:ℤ)+2*D v 3}
def core (v : V) (U : USet) (t : Picks) := mainSet U ∪ auxSet v t
def board (v : V) (U : USet) (t : Picks) := insert (t 0:ℤ) (core v U t)
def keys (v : V) := univ.biUnion fun j : Fin 10 => (rest v).image fun d => extra v j+d
def pad (i : Fin 5) : Fin 7 := ![4,5,5,5,6] i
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

def twin (n : ℕ) (s t : ℤ) (Z : Finset ℤ) := front n s Z ∪ front n t Z
def more (v : V) (r : ℤ) := insert r (insert (-r) (rest v))
def keys2 (v : V) (r : ℤ) := univ.biUnion fun j : Fin 10 => (more v r).image fun d => extra v j+d
structure Ready (N m : ℕ) (v : V) (U : USet) (t : Picks) : Prop extends Dry N m v U t where
  par : (H v + S v) % 2 = 0
  divD : ∀ i, D v i % 3 = 0
  ares : (t 0:ℤ) % 3 = 2
  cres : ∀ x ∈ core v U t, x % 3 = 1
  bounds : ∀ x ∈ board v U t, 108*(N:ℤ) ≤ 10*x ∧ 10*x ≤ 115*(N:ℤ)
  centers : ∀ x ∈ board v U t,
    (5:ℤ) ∣ H v + 2*S v - x ∧
    (∀ d ∈ arms v, (11:ℤ) ∣ H v + S v - (x+d) ∨ (19:ℤ) ∣ H v + S v - (x+d)) ∧
    (H v - x).toNat.Prime ∧ (x + S v).toNat.Prime ∧ (x - S v).toNat.Prime ∧
    ∀ d ∈ arms v, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ x+d
  hits : ∀ i, ∀ x ∈ U i, ∀ d ∈ arms v, ((x:ℤ)+d).toNat.Prime ↔ d = D v i

structure Both (N m : ℕ) (v v' : V) (U : USet) (t : Picks) : Prop extends Ready N m v U t where
  second : Ready N m v' U t
  same : H v + S v = H v' + S v'
  offsets : D v = D v'
  ne : S v ≠ S v'
  sepD : ∀ a ∈ arms v, ∀ b ∈ arms v, (S v'-S v) ∣ a-b → a=b
  far : spaced ((univ.biUnion U) ∪ univ.image t) (keys2 v (S v'))
  only : ∀ b : ℤ, (∀ x ∈ U 0, 0 < (x:ℤ)+b ∧ (x:ℤ)+b ≤ H v+S v ∧
     Real.sqrt (Real.log ((H v + S v : ℤ) : ℝ)) < Real.log ((x:ℤ)+b).toNat.minFac) → b ∈ more v (S v')
end PairV
