import Conjectures.TriangleLogSaving.Gr05.Stage

-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PeakGL

open scoped Topology

open Crown
-- Our GL06 board with paired arms and two contact spacings.
abbrev V := Fin 2 → ℤ
def H (v : V) := v 0
def R (v : V) := v 1
def S (v : V) := 1000*R v
def D (v : V) (i : Fin 4) : ℤ := ![100*R v,102*R v,104*R v,R v] i
def extra (v : V) (j : Fin 10) : ℤ :=
  ![0,0,0,0,0,2*R v,4*R v,0,0,0] j
def arms (v : V) := (univ.image (D v)) ∪ univ.image (fun i => -D v i)
def rest (v : V) := insert (S v) (insert (-S v) (arms v))

structure RangeData (N : ℕ) (v : V) : Prop where
  big : 2000 ≤ N
  hh : (N:ℤ) ≤ H v ∧ 100*H v ≤ 104*(N:ℤ)
  ss : 0 < S v ∧ 100*S v ≤ (N:ℤ)
  ds : 0 < R v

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
   {(t 1:ℤ), (t 1:ℤ)+2*R v, (t 2:ℤ), (t 2:ℤ)+4*R v, (t 3:ℤ), (t 4:ℤ)}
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
  col Z (D v i) y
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
  only : ∀ b : ℤ, (∀ x ∈ U 0, 4*((x:ℤ)+b) ≥ N ∧ (x:ℤ)+b ≤ 2*N ∧
      ((x:ℤ)+b).toNat.Prime) → b ∈ rest v
end PeakGL
