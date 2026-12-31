import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

def oddP (y : ℕ) := (Nat.primesLE y).erase 2

def rat (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/(p:ℝ))

def res (a : ℕ) (S : Finset ℕ) (p : ℕ) :=
  (S.image (· % p)).erase (a % p)

def mulP (P : Finset ℕ) (a : ℕ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - ((res a S p).card : ℝ) / ((p : ℝ)-1))

def choices (Q a k : ℕ) := ((range Q).erase a).powersetCard k

def tau (n : ℕ) := Real.sqrt (Real.log n)

def boundP (n : ℕ) := ⌊Real.exp (tau n)⌋₊

def cutoff (t : ℝ) := ⌊Real.log t / 32⌋₊

def good (P : Finset ℕ) (h a : ℕ) (S : Finset ℕ) (z : ℕ) :=
  ∀ p ∈ P, ∀ b ∈ S, (z+a*h) % p ≠ (b*h) % p

def tw (z : ℕ) : ℝ := if z.Prime then Real.log z else 0

def expo (μ : ℝ) (k : ℕ) := μ^k / k.factorial

end CellP
