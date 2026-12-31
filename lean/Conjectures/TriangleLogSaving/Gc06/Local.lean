import Conjectures.TriangleLogSaving.Gc06.Base
import Conjectures.TriangleLogSaving.Gc06.Signal

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

def ii (A : Finset ℤ) (z : ℤ) : ℝ := if z ∈ A then 1 else 0
def flip {k : ℕ} (ε : Face k) (j : Fin k) : Face k :=
   Function.update ε (some j) (!ε (some j))
def peak {k : ℕ} (s : Ix k → ℤ) (i : Fin 4) := tip s i (fun _ => true)
def clasp {k : ℕ} (s : Ix k → ℤ) : Fin 3 → Finset ℤ :=
  ![{-peak s 1,-peak s 2,peak s 3,-peak s 3},
    {-peak s 0,-peak s 2,peak s 3,-peak s 3},
    {-peak s 0,-peak s 1}]
def mark (F C N : Finset ℤ) (z : ℤ) := sig C N (ii F) z
def hot {k : ℕ} (s : Ix k → ℤ) (i : Fin 4) (C N : Finset ℤ) :=
  mark (full s i) C N
def swing {k : ℕ} (s : Ix k → ℤ) := s (3, none)
def lamp (x : ℝ) := x = 0 ∨ x = 1
end TileC
