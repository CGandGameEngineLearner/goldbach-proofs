import Conjectures.TriangleLogSaving.Dc04.Fourier

-- Applies our verified DC04 Fourier identities.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PhaseWin

open scoped Topology

open DR
def tr (M : ℕ) (f : ℕ → ℂ) (a : ℝ) := ∑ y ∈ range M, f y*e (a*y)
def corr (M : ℕ) (f g : ℕ → ℂ) (n : ℕ) :=
  ∑ y ∈ range M, f y*g ((n+M-y) % M)
def pr (a : ℝ) (k : ℕ) := if k.Prime then e (-a*k) else 0
def wh (x : ℕ) := ⌈(x:ℝ)/Real.sqrt (log x)⌉₊
def primes (x : ℕ) := (range (2*x)).filter Nat.Prime
def mass (s : Finset (ℕ × ℕ)) (a : ℝ) := ∑ z ∈ s, e (a*(z.1*z.2:ℕ))
def gate (s : Finset (ℕ × ℕ)) (n : ℕ) := s.filter fun z => (n-z.1*z.2).Prime
def goodRows (n : ℕ) := ((Icc 2 n) ×ˢ (Icc 2 n)).filter fun h =>
  let p := h.1
  let u := h.2
  p.Prime ∧ n < p^3 ∧ p ≤ u ∧ n ≤ 4*(p*u) ∧ 2*(p*u) < n ∧ n < u.minFac^4
def single (n : ℕ) := ((Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n ∧ x.Prime).image fun x => (x,1)
def early (n : ℕ) := (goodRows n).filter fun h => h.1^5 ≤ n^2
def late (n : ℕ) := (goodRows n).filter fun h => n^2 < h.1^5
def comp (n : ℕ) := (early n).filter fun h => ¬h.2.Prime
def order (x : ℕ) (s : ℕ → Finset (ℕ × ℕ)) :=
  (∀ n ∈ Ico x (2*x), ∀ t ∈ s n, t.1*t.2 < x) ∧
  ∀ t, ∀ n ∈ Ico x (2*x), ∀ l ∈ Ico x (2*x), ∀ k, n ≤ k → k ≤ l →
    t ∈ s n → t ∈ s l → t ∈ s k

end PhaseWin
