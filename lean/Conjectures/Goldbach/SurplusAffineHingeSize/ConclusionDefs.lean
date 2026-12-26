import Conjectures.Goldbach.SurplusAffineHingeSize.Domain

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

def Bridge := ∀ (N n : ℕ) (V : ℝ), 2 ≤ N → 1 ≤ n → 0 < V →
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) * (1:ℝ) *
      max (Real.log (V/(d:ℝ))/Real.log N) 0) =
      cut (lx N) n.primeFactors (Real.log V / Real.log N)

namespace Endgame

def product (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)

def sigma (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * product N

def M (N : ℕ) : ℝ := sigma N * (N:ℝ) / (Real.log N)^2
def Y (N : ℕ) := Real.sqrt N * Real.exp (-3 * (Real.log (Real.log N))^4)
def Z (N : ℕ) (ε : ℝ) := (N : ℝ) ^ ((1:ℝ)/2 + ε)
def lo (N : ℕ) := (N:ℝ) / (Real.log N)^300
def X (N : ℕ) := (Icc (2:ℕ) (N-2)).filter (fun (x : ℕ) =>
  x.Coprime N ∧ lo N ≤ (x:ℝ) ∧ lo N ≤ ((N-x:ℕ):ℝ))
def P (n : ℕ) : ℝ := if n.Prime then 1 else 0
def B (N : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if (∑ r ∈ n.primeFactors, n.factorization r) = 2 ∧
     (∀ r ∈ n.primeFactors, N < r^3) ∧
     (n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c).Nonempty then 1 else 0
def hinge (N : ℕ) (V : ℝ) (g n : ℕ) : ℝ :=
  if g ∣ n then
    ∑ d ∈ (n/g).divisors, (ArithmeticFunction.moebius d:ℝ) * (1:ℝ) *
      max (Real.log (V/(g:ℝ)/(d:ℝ))/Real.log N) 0
  else 0

def br (N : ℕ) (f h : ℕ → ℝ) := (∑ x ∈ X N, f x * h (N-x)) / M N
def height (N g : ℕ) (V : ℝ) := Real.log (V/(g:ℝ)) / Real.log N

end Endgame
end SASH
