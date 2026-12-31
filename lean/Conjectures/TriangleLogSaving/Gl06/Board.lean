import Conjectures.TriangleLogSaving.Gl06.Setup
import Conjectures.TriangleLogSaving.Gr05.Stage

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology

open Crown
-- The underlying arena, free set and lag are from our verified GR05.
def mainSet (U : Finset ℕ) := U.image (fun x => (x:ℤ))
def smallSet (v : V) := (Icc 2 (9:Fin 10)).image (row v)
def core (v : V) (U : Finset ℕ) := mainSet U ∪ smallSet v
def board (v : V) (U : Finset ℕ) := insert (row v 1) (core v U)
def spanN (v : V) := (H v + S v).toNat
def face (n : ℕ) (x : ℤ) := ((n:ℤ)-x).toNat
def mirror (n : ℕ) (E : Finset ℕ) : Set ℤ := {y | ∃ e ∈ E, y = (n:ℤ)-e}
def liftW (n : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) (y : ℤ) := if y ∈ mirror n E then w (face n y) else 0
def front (n : ℕ) (s : ℤ) (Z : Finset ℤ) := Z.image fun x => face n (x+s)
def col (Z : Finset ℤ) (d y : ℤ) : ℝ := (if y-d ∈ Z then 1 else 0) + (if y+d ∈ Z then 1 else 0)
structure Dry (N : ℕ) (v : V) (U : Finset ℕ) : Prop extends RangeData N v where
  bigU : 200 ≤ U.card
  boundsU : ∀ x ∈ U, 109*(N:ℤ) ≤ 10*(x:ℤ) ∧ 10*(x:ℤ) ≤ 114*(N:ℤ) ∧
     ∀ j : Fin 6, 0 < j → (x:ℤ)+4*S v < X v j
  separate : spaced U (rest v)

structure Ready (N : ℕ) (v : V) (U : Finset ℕ) : Prop extends Dry N v U where
  par : (H v + S v) % 2 = 0
  divD : ∀ i, D v i % 3 = 0
  centers : ∀ x ∈ board v U, (x % 3 = if x = row v 1 then 2 else 1) ∧
    (5:ℤ) ∣ H v + 2*S v - x ∧
    (∀ d ∈ arms v, (11:ℤ) ∣ H v + S v - (x+d) ∨ (19:ℤ) ∣ H v + S v - (x+d)) ∧
    (H v - x).toNat.Prime ∧ (x + S v).toNat.Prime ∧ (x - S v).toNat.Prime ∧
    ∀ d ∈ arms v, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ x+d
  hits : ∀ x ∈ mainSet U, ∀ i, (x + D v i).toNat.Prime ∧ (i ≠ 3 → (x - D v i).toNat.Prime)
  only : ∀ t : ℤ, (∀ x ∈ U, 0 < (x:ℤ)+t ∧ (x:ℤ)+t ≤ H v+S v ∧
     Real.sqrt (Real.log ((H v + S v : ℤ) : ℝ)) < Real.log ((x:ℤ)+t).toNat.minFac) → t ∈ rest v
end SpanG
