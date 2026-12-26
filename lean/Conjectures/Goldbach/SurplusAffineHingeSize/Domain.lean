import Conjectures.Goldbach.SurplusAffineHingeSize.Band

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

def width (N : ℕ) := (Real.log N)^(-0.98:ℝ)
def rows (N g : ℕ) := (Icc 1 (N/g)).filter fun (n : ℕ) =>
  g*n < N ∧ (N:ℝ)/(Real.log N)^300 ≤ (g:ℝ)*n ∧
    ∀ r ∈ (N-g*n).primeFactors, N < r^3 ∧ r.Prime
def bad (X : ℕ) := (Icc 1 X).filter (fun (n : ℕ) =>
       (Real.log X)^40 < (n:ℝ) / (∏ p ∈ n.primeFactors, (p:ℝ)) ∨
       ∀ p ∈ n.primeFactors, (p:ℝ) ≤ Real.exp (Real.sqrt (Real.log X)))
def location (N m q : ℕ) := lx N q + ∑ p ∈ m.primeFactors, lx N p

def RowBound :=
  ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^(1/2-δ) →
    ∀ b : ℝ, δ/2 ≤ b → b + lx N g ≤ 0.501 →
      (∑ n ∈ rows N g, |cut (lx N) n.primeFactors b|) ≤
        C * (∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)) *
          (N:ℝ) / (Real.log N)^2 / (g.totient:ℝ)
end SASH
