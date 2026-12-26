import Mathlib

noncomputable section
open Finset Filter
open scoped Classical
namespace SAPB

def R (N : ℕ) (c : ℝ) := ((Icc 1 N).filter fun p => p.Prime ∧ N < p^3 ∧ (p:ℝ) ≤ (N:ℝ)^c).filter fun p => ¬p ∣ N
def D (N : ℕ) := N.primeFactors.filter fun p => N < p^3
def Q (N : ℕ) (v : ℝ) := ((Ioc ⌊Real.sqrt N⌋₊ ⌊v⌋₊).filter Nat.Prime) \ D N
def L (N : ℕ) := Real.log N
def lo (N : ℕ) := (N:ℝ) / L N ^ 300
def X (N : ℕ) := (Icc 2 (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo N ≤ (x:ℝ) ∧ lo N ≤ ((N-x:ℕ):ℝ)
def Y (N : ℕ) := Real.sqrt N * Real.exp (-3 * (Real.log (L N))^4)
def F (N : ℕ) := (Icc 1 N).filter fun (d : ℕ) => (d:ℝ) ≤ Y N ∧ d.Coprime N
def B (N : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if (∑ r ∈ n.primeFactors, n.factorization r) = 2 ∧ (∀ r ∈ n.primeFactors, N < r^3) ∧
      (n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c).Nonempty then 1 else 0
def J (N : ℕ) := Icc 0 ⌈L N ^ 9⌉₊
def bin (N p : ℕ) := ⌈Real.log p * L N ^ 8⌉₊
def U (N j : ℕ) := Real.exp ((j:ℝ) / L N ^ 8)
def A (N : ℕ) (c : ℝ) (j : ℕ) := (R N c).filter fun p => bin N p = j
def Z (N j : ℕ) := Q N ((N:ℝ) / U N j)
def pairs (N : ℕ) (c : ℝ) := (J N).biUnion fun j => A N c j ×ˢ Z N j
def vals (N : ℕ) (c : ℝ) := (pairs N c).image fun z => z.1*z.2

lemma memR {p N : ℕ} {c : ℝ} (hp : p ∈ R N c) :
    (1 ≤ p ∧ p ≤ N) ∧ (p.Prime ∧ N < p^3 ∧ (p:ℝ) ≤ (N:ℝ)^c) ∧ ¬p ∣ N := by
  simpa [R, and_assoc] using hp
end SAPB
