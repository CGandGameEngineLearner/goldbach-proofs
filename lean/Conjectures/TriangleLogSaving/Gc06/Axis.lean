import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

abbrev Ix (k : ℕ) := Fin 4 × Option (Fin k)
def axes (k : ℕ) (i : Fin 4) : Finset (Ix k) :=
  (univ.filter fun j => j.1 = i ∧ (i ≠ 3 ∨ j.2 ≠ none))
def digit {k : ℕ} (i : Fin 4) (ε : Option (Fin k) → Bool) (j : Ix k) : ℤ :=
  if j ∈ axes k i then (if ε j.2 then 1 else -1) else 0
def shape (k : ℕ) (i : Fin 4) : Finset (Ix k → ℤ) := univ.image (digit i)
def enc {I : Type} [Fintype I] (s d : I → ℤ) := ∑ j, d j * s j
def distBound (k : ℕ) := (32:ℕ)*2^(3*2^k)
def Free {I : Type} [Fintype I] (s : I → ℤ) (r : ℕ) : Prop :=
  ∀ d : I → ℤ, (∀ j, |d j| ≤ (r:ℤ)) → enc s d = 0 → ∀ j, d j = 0

abbrev Vec (k : ℕ) := ℤ × (Ix k → ℤ)
def kills {k : ℕ} (U : Fin 4 → Finset (Vec k)) (h : Fin 4 → Vec k → ℝ) : Prop :=
  ∀ f : Vec k → ℝ, ∑ i, ∑ x ∈ U i, ∑ d ∈ shape k i, h i x * f (x + (0,d)) = 0
end TileC
