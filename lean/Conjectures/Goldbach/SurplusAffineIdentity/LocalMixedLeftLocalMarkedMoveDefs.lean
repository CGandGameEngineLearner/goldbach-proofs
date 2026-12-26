import Mathlib

noncomputable section
open Finset Filter
open scoped Classical
namespace SAXIMV

def L (N : ℕ) := Real.log (N:ℝ)
def sigma (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)
def M (N : ℕ) : ℝ := sigma N * (N:ℝ) / (L N)^2
def Y (N : ℕ) := Real.sqrt N * Real.exp (-3 * (Real.log (L N))^4)
def Z (N : ℕ) (ε : ℝ) := (N : ℝ) ^ ((1:ℝ)/2 + ε)
def lo (N : ℕ) := (N:ℝ) / (L N)^300
def X (N : ℕ) := (Icc (2:ℕ) (N-2)).filter (fun (x : ℕ) =>
  x.Coprime N ∧ lo N ≤ (x:ℝ) ∧ lo N ≤ ((N-x:ℕ):ℝ))
def P (n : ℕ) : ℝ := if n.Prime then 1 else 0
def U (_ : ℕ) : ℝ := 1
def mu (d : ℕ) := (ArithmeticFunction.moebius d : ℝ)
def R (N : ℕ) (c : ℝ) := (Icc 1 N).filter (fun r => r.Prime ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c)
def A (N : ℕ) (c : ℝ) (n : ℕ) := n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
def h (N r : ℕ) : ℝ := 1/(1-Real.log r/L N)
def C (N : ℕ) (c : ℝ) (n : ℕ) := 1 + ∑ r ∈ A N c n, h N r
def B (N : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if (∑ r ∈ n.primeFactors, n.factorization r) = 2 ∧
     (∀ r ∈ n.primeFactors, N < r^3) ∧
     (A N c n).Nonempty then 1 else 0
def t (N : ℕ) (V : ℝ) (d : ℕ) := Real.log (V/(d:ℝ)) / L N
def S (N : ℕ) (V : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, mu d * f d * max (t N V d) 0
def T (N : ℕ) (V : ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, mu d * U d * t N V d
def hinge (N : ℕ) (V : ℝ) (g n : ℕ) : ℝ :=
  if g ∣ n then S N (V/g) U (n/g) else 0
def br (N : ℕ) (f g : ℕ → ℝ) := (∑ x ∈ X N, f x * g (N-x)) / M N

def HingeMove : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ (N:ℝ)^(1/2-δ) →
      (g.totient:ℝ) * br N (P+B N (1/2-δ))
        (fun n => |hinge N (Y N) g n - hinge N (Z N ε) g n|) ≤ η

end SAXIMV
