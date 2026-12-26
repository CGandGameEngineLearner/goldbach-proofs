import Conjectures.TriangleLogSaving.Dy14.Progressions
import Conjectures.TriangleLogSaving.Dy14.Unmark
import Conjectures.TriangleLogSaving.Dy14.MarkFacts
import Conjectures.TriangleLogSaving.Dy14.FactorBudget

/-! A family of sparse divisibility tests and a uniform sieve majorant
    for a single rough multiplier. -/

namespace TriangleDensity.Thin
open Finset Filter KcSieveInterior
noncomputable section

def Far (N d : ℕ) : Prop :=
  1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) ∧
    ∀ p : ℕ, p.Prime → p ∣ d → (N : ℝ) ^ (1 / 10 : ℝ) < (p : ℝ)

def Smooth (N a : ℕ) : Prop :=
  1 ≤ a ∧ a.Coprime N ∧ (a : ℝ) ≤ (N : ℝ) ^ (1 / 50 : ℝ) ∧
    ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz zeta N

def sievePoly (J : Finset ℕ) (c : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ h ∈ J, if h ∣ v then c h else 0

def SelbergBound (C : ℝ) (N : ℕ) (J : Finset ℕ) (c : ℕ → ℝ) : Prop :=
  (∀ h ∈ J, 1 ≤ h ∧ (h : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) ∧
    ∀ q ∈ h.primeFactors, zz zeta N < (q : ℝ)) ∧
  (∀ v : ℕ, 0 ≤ sievePoly J c v) ∧
  (∀ v ∈ central N, v.Prime → 1 ≤ sievePoly J c v) ∧
  (∑ h ∈ J, |c h|) ≤ (N : ℝ) ^ (1 / 20 : ℝ) ∧
  (∑ h ∈ J, |c h| / (h : ℝ)) ≤ (1 + lg N) ^ 4 ∧
  0 ≤ lg N * V2 zeta N 1 * (∑ h ∈ J, c h / (h : ℝ)) ∧
  lg N * V2 zeta N 1 * (∑ h ∈ J, c h / (h : ℝ)) ≤ C

def SelbergInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Dyadic N →
    ∃ (J : Finset ℕ) (c : ℕ → ℝ), SelbergBound C N J c

def avg (N : ℕ) (w f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 (N - 1), w n * f n

def Majorant (C t : ℝ) (N d : ℕ) : Prop :=
  ∃ (κ : ℝ) (w : ℕ → ℝ), 0 ≤ κ ∧ κ ≤ C ∧ (∀ n ∈ Icc 1 (N - 1), 0 ≤ w n) ∧
    (∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) →
      (d : ℝ) * mean N (fun n => Unmark.hit d n * f n) ≤ avg N w f) ∧
    (∀ a : ℕ, Smooth N a →
      |avg N w (Unmark.hit a) - κ * Unmark.density a| ≤ t * Unmark.density a)

def MajorantInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in atTop, Dyadic N →
    ∀ d : ℕ, Far N d → Majorant C t N d

def exponent (i : ℕ) : ℝ := 1 / ((i : ℝ) + 11)

def averageMark (k N n : ℕ) : ℝ :=
  (∑ i ∈ range k, Unmark.weight (exponent i) N n) / (k : ℝ)

def Removal : Prop :=
  ∀ t : ℝ, 0 < t → ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ N : ℕ in atTop, Dyadic N →
    ∀ d : ℕ, Far N d →
      |mean N (fun n => (averageMark k N n - 1) * Unmark.hit d n)| ≤ t / (d : ℝ)

def pool (N b : ℕ) : Finset ℕ :=
  (Icc 2 N).filter fun p =>
    p.Prime ∧ N ^ b < p ^ 100 ∧ p ^ 100 ≤ 2 ^ 100 * N ^ b

def h (N b : ℕ) : ℝ := ∑ p ∈ pool N b, 1 / ((p : ℝ) - 1)

def g (N b : ℕ) : ℝ := ∑ p ∈ pool N b, 1 / (p : ℝ)

def H (N : ℕ) : ℝ := h N 17 * h N 20 * h N 23

def G (N : ℕ) : ℝ := g N 17 * g N 20 * g N 23

def triples (N : ℕ) : Finset (ℕ × ℕ × ℕ) := pool N 17 ×ˢ pool N 20 ×ˢ pool N 23

def modulus (z : ℕ × ℕ × ℕ) : ℕ := z.1 * z.2.1 * z.2.2

def hits (N n : ℕ) : ℝ := ∑ z ∈ triples N, Unmark.hit (modulus z) n

def tripleSum (N : ℕ) : ℝ :=
  ∑ p ∈ pool N 17, ∑ q ∈ pool N 20, ∑ r ∈ pool N 23,
    ∑ t ∈ (Icc 1 N).filter (fun t => 3 * N ≤ 8 * (p * q * r * t) ∧
      8 * (p * q * r * t) ≤ 5 * N), primeLog (N - p * q * r * t)

end
end TriangleDensity.Thin
