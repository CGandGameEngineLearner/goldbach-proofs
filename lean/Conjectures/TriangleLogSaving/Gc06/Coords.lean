import Conjectures.TriangleLogSaving.Gc06.Basis

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

abbrev Face (k : ℕ) := Option (Fin k) → Bool
def bit (b : Bool) : ℤ := if b then 1 else -1
def wave {k : ℕ} (i : Fin 4) (ε : Face k) (j : Ix k) : ℤ :=
  if j.1 = i then bit (ε j.2) else 0
def tip {k : ℕ} (s : Ix k → ℤ) (i : Fin 4) (ε : Face k) : ℤ :=
  ∑ j, bit (ε j) * s (i,j)
def slab {k : ℕ} (s : Ix k → ℤ) (η : Fin k → Bool) : ℤ :=
  ∑ j, bit (η j) * s (3,some j)
def BasisOK {k : ℕ} (s : Ix k → ℤ) : Prop :=
  (∀ i : Fin 4, Function.Injective (tip s i)) ∧ Function.Injective (slab s) ∧
  seed s = univ.image (slab s)
end TileC
