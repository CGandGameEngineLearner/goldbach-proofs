import Mathlib
import Conjectures.TriangleLogSaving.Gv03.Defs

-- Our earlier GV03 provides the prime threshold and weight.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairG

open scoped Topology

open CellP
def residue (N l u Q r a b : ℕ) := (Ico l u).filter fun z =>
  z % Q = r % Q ∧ ∀ p ∈ oddP (boundP N), (z+a) % p ≠ b % p
def dens (N Q a b : ℕ) : ℝ := ∏ p ∈ oddP (boundP N),
  (1 - if p ∣ Q ∨ a % p = b % p then 0 else ((p:ℝ)-1)⁻¹)
def safe (N u : ℕ) : Prop := ∀ p ∈ oddP (boundP N), ¬ p ∣ u
def pair (N : ℕ) (d : ℤ) := (Icc 1 N).filter fun (z : ℕ) =>
  z.Prime ∧ ∃ y ∈ Icc (1:ℕ) N, y.Prime ∧ (y:ℤ) = (z:ℤ)+d
def triple (N d e : ℕ) := (Icc 1 N).filter fun u =>
  Odd u ∧ d < u ∧ e < u ∧ (u-d).Prime ∧ (u-e).Prime ∧ safe N u
def adj (n : ℕ) : ℝ := (n:ℝ) / (Nat.totient n : ℝ)
def mD (n : ℕ) := (range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt (Real.log n)) then (2:ℕ)^j else 0

end PairG
