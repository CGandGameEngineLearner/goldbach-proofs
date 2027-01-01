import Conjectures.TriangleLogSaving.Gc06.Axis

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

def cardX (k : ℕ) := 2^k
def full {k : ℕ} (s : Ix k → ℤ) (i : Fin 4) : Finset ℤ :=
  univ.image fun ε : Option (Fin k) → Bool => ∑ j, (if ε j then (1:ℤ) else -1) * s (i,j)
def seed {k : ℕ} (s : Ix k → ℤ) : Finset ℤ := (shape k 3).image (enc s)
def allF {k : ℕ} (s : Ix k → ℤ) := univ.biUnion (full s)
def nbs {k : ℕ} (s : Ix k → ℤ) (j : Fin k) :=
  univ.image (fun i => 2*s (i,some j)) ∪ univ.image (fun i => -(2*s (i,some j)))
def UnitS {k : ℕ} (s : Ix k → ℤ) := Free s (distBound k) ∧ (∀ j, 0 < s j) ∧
   ∀ (i : Fin 4) (j : Fin k), ∃ n : ℕ, s (i,some j) = (2*(n:ℤ)+1) * s (3,some j)
end TileC
