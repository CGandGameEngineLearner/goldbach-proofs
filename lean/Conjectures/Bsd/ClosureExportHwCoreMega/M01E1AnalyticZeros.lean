import Mathlib

/-!
Faithful zero-sugar signature export for HeckeWeil E1 analytic zeros,
log-derivative oscillation, Hadamard difference formula, and degree-one
unramified primes. Disjoint from E1.Digamma slices in ErZeroMacro.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/HeckeWeil/E1/Zeros
- OAI/NumberTheory/HeckeWeil/E1/LogBound
- OAI/NumberTheory/HeckeWeil/E1/Hadamard
- OAI/NumberTheory/HeckeWeil/E1/PrimeOne
-/

noncomputable section

namespace Conjectures.Bsd.HwCoreMega.E1

open Set Filter Topology Complex Metric NumberField
open scoped ComplexConjugate Classical

/-- Zeros of a nonzero entire function, indexed with multiplicity. -/
structure Root (f : ℂ → ℂ) where
  val : ℂ
  idx : Fin (analyticOrderNatAt f val)

/-- Entire and not identically zero. -/
structure Entire (f : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ f
  ne : ∃ z : ℂ, f z ≠ 0

/-- Little-oh of quadratic exponential growth globally. -/
def SmallGrowth (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C + ε * ‖z‖ ^ 2)

/-- Reflection about the critical line Re = 1/2. -/
def reflect (s : ℂ) : ℂ := 1 - conj s

/-- Difference kernel for `s` and its reflection. -/
def splitKernel (s ρ : ℂ) : ℂ :=
  (s - ρ)⁻¹ - (reflect s - ρ)⁻¹

/-- Reduced number field hypothesis: totally complex, containing a primitive
6th root of unity and a square root of 2. -/
class ReducedField (K : Type*) [Field K] : Prop extends NumberField.IsTotallyComplex K where
  sixth : ∃ x : K, IsPrimitiveRoot x 6
  sqrt2 : ∃ x : K, x ^ 2 = 2

/-- Finite place of a number field as a height-one prime ideal. -/
abbrev FinPlace (K : Type*) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

/-- Local degree-one unramified prime (e = f = 1, equivalently absNorm is prime). -/
abbrev PrimeOne (K : Type*) [Field K] [NumberField K] :=
  {v : FinPlace K // Nat.Prime v.asIdeal.absNorm}

/-- Underlying rational prime of a degree-one place as a real number. -/
def PrimeOne.p {K : Type*} [Field K] [NumberField K] (v : PrimeOne K) : ℝ :=
  (v.val.asIdeal.absNorm : ℝ)

/-- Degree-one places up to norm threshold `x`. -/
def PrimeOne.uptoSet (K : Type*) [Field K] [NumberField K] (x : ℝ) : Set (PrimeOne K) :=
  {v : PrimeOne K | v.p ≤ x}

/-- Log-derivative oscillation bound in a zero-free disk (E1.LogBound). -/
def LogDerivDistProp : Prop :=
  ∀ (f : ℂ → ℂ) (a z : ℂ) (R M : ℝ),
    0 < R → 0 < M →
    DifferentiableOn ℂ f (ball a (4 * R)) →
    (∀ w ∈ ball a (4 * R), f w ≠ 0) →
    (∀ w ∈ ball a (4 * R), ‖f w‖ ≤ ‖f a‖ * Real.exp M) →
    dist z a < R →
    dist (logDeriv f z) (logDeriv f a) ≤ (8 * M / R ^ 2) * dist z a

/-- Strip Hadamard difference formula (E1.Hadamard). -/
def HadamardStripProp : Prop :=
  ∀ (f : ℂ → ℂ), Entire f → SmallGrowth f →
    (∀ ρ : ℂ, f ρ = 0 → ρ.re ∈ Icc (0 : ℝ) 1) →
    ∀ s : ℂ, 1 < s.re →
      HasSum (fun r : Root f => (splitKernel s r.val).re)
        (logDeriv f s - logDeriv f (reflect s)).re

/-- Finiteness and linear counting bound for degree-one places (E1.PrimeOne). -/
def PrimeOneCountProp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : ℝ), 0 ≤ x →
    (PrimeOne.uptoSet K x).Finite ∧
      ((PrimeOne.uptoSet K x).ncard : ℝ) ≤ (Module.finrank ℚ K : ℝ) * x

end Conjectures.Bsd.HwCoreMega.E1
