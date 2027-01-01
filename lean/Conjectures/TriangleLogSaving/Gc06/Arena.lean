import Conjectures.TriangleLogSaving.Gc06.Scene
import Conjectures.TriangleLogSaving.Gr05.Stage

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open Crown
-- Adapted from our GR07 and GR05.
variable {k : ℕ}

def face (n : ℕ) (x : ℤ) := ((n:ℤ)-x).toNat
def mirror (n : ℕ) (E : Finset ℕ) : Set ℤ := {y | ∃ e ∈ E, y = (n:ℤ)-e}
def liftW (n : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) (y : ℤ) := if y ∈ mirror n E then w (face n y) else 0
def front (n : ℕ) (s : ℤ) (Z : Finset ℤ) := Z.image fun x => face n (x+s)
def V.P (v : V k) := front v.n v.S v.X
def V.Q (v : V k) := front v.n (-v.S) v.X
def V.E (v : V k) := free v.n v.P v.Q
def V.panel (v : V k) (i : Fin 4) (x : ℕ) := v.col i ((v.n:ℤ)-x)

def passes (H S t : ℤ) :=
  0 < t ∧ t ≤ H+S ∧ Real.sqrt (log (((H+S).toNat:ℕ):ℝ)) < log (t.toNat.minFac)

def center (N : ℕ) (s : Ix k → ℤ) (S H x : ℤ) : Prop :=
    (H + 10*S ≤ 2*x ∧ 100*x ≤ 54*(N:ℤ)) ∧
    (∀ b ∈ seed s, (H - (x+b)).toNat.Prime ∧ ¬ (H + 2*S - (x+b)).toNat.Prime) ∧
    (∀ b ∈ ports s S, (x+b).toNat.Prime) ∧
    ∀ d ∈ allF s, ¬ (H + S - (x+d)).toNat.Prime ∧
      √(log (((H + S).toNat:ℕ):ℝ)) < log (x+d).toNat.minFac

structure RangeData (N : ℕ) (s : Ix k → ℤ) (S H : ℤ) : Prop where
  big : 2000 ≤ N
  hh : (N:ℤ) ≤ H ∧ 100*H ≤ 104*(N:ℤ)
  ss : 0 < S ∧ 100*S ≤ (N:ℤ)
  unit : UnitS s
  tiny : ∀ z ∈ extra s ∪ (seed s ∪ allF s), 10*|z| ≤ S

structure Ready (N m : ℕ) (v : V k) : Prop extends Dry v where
  ran : RangeData N v.s v.S v.H
  large : 2 ≤ m
  ua : v.U.card = 10*m
  ab : v.A.card = m
  apart : Disjoint v.U v.A
  nu : (insert v.a v.aux).card ≤ m
  nr : v.R.card ≤ m
  par : (v.H + v.S) % 2 = 0
  ares : v.a % 5 = 4
  cres : ∀ x ∈ v.C ∪ v.R, x % 5 = 1
  divD : ∀ x ∈ allF v.s, x % 5 = 0
  centers : ∀ x ∈ v.Z, center N v.s v.S v.H x
  hits : ∀ x ∈ v.Z, ∀ d ∈ allF v.s,
    ((x:ℤ)+d).toNat.Prime ↔ x ∉ v.U ∨ d ∈ full v.s 3
  only : ∃ f : ℤ → ℤ, ∀ t : ℤ, t ∉ allF v.s → ∃ x ∈ v.A,
    (t ∈ ports v.s v.S ∨ ¬ passes v.H v.S (x+t)) ∧
    ∀ y ∈ v.R, t+x-y ∉ allF v.s ∧ f t < f (t+x-y)
end TileC
