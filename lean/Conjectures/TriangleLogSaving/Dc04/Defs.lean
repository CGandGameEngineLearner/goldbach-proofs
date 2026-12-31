import Mathlib

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

open scoped Topology

def primes (x : ℕ) := (Icc 2 x).filter Nat.Prime
def prodP (s : Finset ℕ) := ∏ p ∈ s, p
def mods (K : ℕ) := (primes K).powerset.filter fun s => prodP s ≤ K

def rho (p n : ℕ) : ℝ := if p ∣ n then -1 else 1 / ((p:ℝ)-1)
def sig (p n : ℕ) : ℝ := -rho p n / ((p:ℝ)-1)
def term (s : Finset ℕ) (n : ℕ) := ∏ p ∈ s, rho p n
def shift (s : Finset ℕ) (n : ℕ) := ∏ p ∈ s, sig p n
def approx (K n : ℕ) := ∑ s ∈ mods K, term s n
def series (K n : ℕ) := ∑ s ∈ mods K, shift s n
def full (n : ℕ) := 2 * ∏ p ∈ (Icc 3 n).filter Nat.Prime,
 (1 - 1/((p:ℝ)-1)^2) * (if p ∣ n then ((p:ℝ)-1)/((p:ℝ)-2) else 1)
def wt (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
def res (K n : ℕ) := wt n - approx K n

def e (x : ℝ) := Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
def near (M : ℕ) (a : ℝ) (K : ℕ) :=
  ∃ b : ℕ, 1 ≤ b ∧ b ≤ K ∧ ∃ z : ℤ, |a*b - z| * M ≤ K

def FT (M : ℕ) (f : ℕ → ℝ) (a : ℝ) : ℂ :=
  ∑ x ∈ range M, (f x:ℂ) * e (a*x)
def block (l u : ℕ) (a : ℝ) : ℂ := ∑ x ∈ Ico l u, (wt x:ℂ) * e (a*x)
def conv (M K p l u n : ℕ) : ℝ :=
  ∑ q ∈ Ico l u, wt q * res K ((n+M-p*q) % M)
end DR
