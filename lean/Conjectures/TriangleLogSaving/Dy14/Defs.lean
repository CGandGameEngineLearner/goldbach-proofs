import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorTypeDefs

/-! Central prime averages, marked divisors, and the two inputs for the
    comparison. We use the multiplier sets of KcSieveInterior. -/

namespace TriangleDensity

open Finset KcSieveInterior
open scoped Classical
noncomputable section

def Dyadic (N : ℕ) : Prop := ∃ k : ℕ, 12 ≤ k ∧ N = 2 ^ k

def bands : ℕ := 32

def zeta : ℝ := 1 - 1 / 1000000

def eta : ℝ := 3 / 8

def lg (N : ℕ) : ℝ := Real.log (N : ℝ)

def central (N : ℕ) : Finset ℕ := Icc (u0 eta N) (v0 eta N)

def primeLog (v : ℕ) : ℝ := if v.Prime then Real.log (v : ℝ) else 0

def mean (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ v ∈ central N, primeLog v * f (N - v)) / (N : ℝ)

def marks (e : ℝ) (N n : ℕ) : ℝ :=
  (((Aset e N bands).filter (fun a => a ∣ n)).card : ℝ) / Vn e N bands

def MarkedSmall (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 / 10 → ∀ t : ℝ, 0 < t →
    ∀ᶠ N : ℕ in Filter.atTop, Dyadic N →
      |mean N (fun n => marks e N n * f N n)| ≤ t

def SmallMean (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ N : ℕ in Filter.atTop, Dyadic N → |mean N (f N)| ≤ t

def Stable (N : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ a n : ℕ, 1 ≤ a → 1 ≤ n → a * n ≤ N →
    Squarefree a → a.primeFactors.card = bands →
    (∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz zeta N) → f (a * n) = f n

def localSum (N a h l r : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc l r, if h ∣ N - a * n ∧
    (∀ p ∈ (N - a * n).primeFactors, zz zeta N < (p : ℝ)) then f n else 0

def LocalControl (s : ℝ) (N : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ a h l r : ℕ, 1 ≤ a → (a : ℝ) ≤ (N : ℝ) ^ s → a.Coprime N →
    (∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz zeta N) →
    1 ≤ h → (h : ℝ) ≤ (N : ℝ) ^ (2 * s) → h.Coprime N →
    (∀ p ∈ h.primeFactors, zz zeta N < (p : ℝ)) →
    1 ≤ l → l ≤ r → a * r < N →
    |localSum N a h l r f| ≤
      (N : ℝ) / ((a : ℝ) * h * lg N ^ 12) + (N : ℝ) ^ (1 - 5 * s)

def cut (s : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ) ^ s⌋₊

def testWeight (e : ℝ) (N : ℕ) (f : ℕ → ℝ) : ℕ → ℂ :=
  Fc e eta N bands (fun n => (f n : ℂ))

def first (s : ℝ) (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 (cut s N), ∑ g ∈ Icc 1 N,
    nu (zz zeta N) d * Rz (zz zeta N) g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)

def second (s : ℝ) (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 (cut s N), ∑ j ∈ Icc 1 (cut s N), ∑ g ∈ Icc 1 N,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) *
      Rz (zz zeta N) (d * j) * Rz (zz zeta N) g * F (d * j * g)

def third (s : ℝ) (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc (cut s N + 1) N, ∑ r ∈ Icc (cut s N + 1) N,
    nu (zz zeta N) d * cV ((N : ℝ) ^ s) r * Rz (zz zeta N) r * F (d * r)

def PrimeBand (s : ℝ) (N : ℕ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ N < p ^ 2 ∧ (p : ℝ) ≤ (N : ℝ) ^ (1 - 1000 * s)

def mass (P : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∑ p ∈ P, w p / (p : ℝ)

def score (P : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then w p else 0

def centered (N : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ≤ N then score P w n - mass P w else 0

def signedScore (N : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ≤ N then (-1 : ℝ) ^ n.primeFactorsList.length * score P w n else 0

end
end TriangleDensity
