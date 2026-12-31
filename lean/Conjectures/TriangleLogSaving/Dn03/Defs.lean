import Mathlib

open Finset
open scoped Classical

namespace DN03

def N : ℕ := 82990547640
def k : ℕ := 3^20
def D : ℕ := 9218586
def cell (j i : ℕ) : ℕ := N/4+1+2*(j+k*i)
def col (j : ℕ) := (range 3).image (cell j)
def A := (range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x

def Live (rev : Bool) (h j : ℕ) : Prop :=
  j ∈ A ∧ ∃ b ∈ A, b ≠ j ∧
    (if rev then (b+j) % k = h else ((j+h) % k = b ∨ (b+h) % k = j))

def Start (rev : Bool) (h a : ℕ) : Prop :=
  Live rev h a ∧ ∃ p w r i q l s v : ℕ,
    4363 ≤ p ∧ p ≤ 4501 ∧ p.Prime ∧ D < w ∧ w.Prime ∧ cell a 2 = p*w ∧
    Live rev h r ∧ i < 3 ∧ cell r i = p*q ∧ 4600000 < q ∧ q ≤ D ∧ q.Prime ∧
    Live rev h l ∧ s < 3 ∧ cell l s = q*v ∧ 4363 ≤ v ∧ v ≤ 9021 ∧ v.Prime ∧ v ≠ p

def Check : Prop :=
  ∀ (rev : Bool) (h : ℕ), h < k → ∀ a b, Start rev h a → Start rev h b → a = b

end DN03
