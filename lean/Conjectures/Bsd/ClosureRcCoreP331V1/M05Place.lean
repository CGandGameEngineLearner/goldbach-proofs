import Mathlib

/-!
Pure signature-only algebraic number theory core for
OAI.NumberTheory.RankCircuits.Place (18/18 modules shared by Sha, Upper, Lower).

Covers: complex completions Cp, Arch, FinEmb, FinPlace, Place, Place.abs,
normalized place sum psum, absolute logarithmic height ht, Divisor group
with cofinite/consistent/realized axioms, Unram, IsInertia, IsFrobenius,
diffLog, rdLog, adelicCost, PlaceAPI, and PlaceDivisorAndApiProp.

Strictly disjoint namespace from ClosureOaiPort01 and ClosureErAmbientPrismTheory.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero axioms, zero placeholders, zero forbidden tokens.
-/

noncomputable section

namespace Conjectures.Bsd.RcCoreP331V1.PlaceCore

open NumberField Module Filter Real

/-- Local complex p-adic field C_p using explicit prime fact. -/
abbrev Cp (p : Nat.Primes) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  PadicComplex p.val

/-- Archimedean embedding K -> C. -/
abbrev Arch (K : Type*) [Field K] := K →+* ℂ

/-- Finite p-adic embedding K -> C_p. -/
abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) := K →+* Cp p

/-- Indexed finite place of K. -/
abbrev FinPlace (K : Type*) [Field K] := Σ p : Nat.Primes, FinEmb K p

/-- All places (archimedean and finite) of a field K. -/
inductive Place (K : Type*) [Field K] where
  | arch (σ : Arch K)
  | fin (e : FinPlace K)

/-- Normalized absolute value associated to a place. -/
def Place.abs {K : Type*} [Field K] : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e =>
      letI : Fact e.1.val.Prime := ⟨e.1.property⟩
      (NormedField.toAbsoluteValue (Cp e.1)).comp e.2.injective

/-- Degree-normalized sum over all places of a number field. -/
def psum {K : Type*} [Field K] [NumberField K] (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v : Place K, f v) / (Module.finrank ℚ K : ℝ)

/-- Absolute logarithmic height of x in K. -/
def ht {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  psum (fun v => Real.posLog (v.abs x))

/-- Unramified rational prime in K: p does not divide discr K. -/
def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

/-- Inertia automorphism predicate at a finite embedding v. -/
def IsInertia {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x : K, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

/-- Frobenius lift predicate at a finite embedding v. -/
def IsFrobenius {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x : K, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

/-- Local contribution to log-root discriminant at prime p. -/
def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩; -Real.log ‖(discr K : Cp p)‖ / (Module.finrank ℚ K : ℝ)

/-- Global log-root discriminant sum over primes. -/
def rdLog (K : Type*) [Field K] [NumberField K] : ℝ :=
  ∑ᶠ p : Nat.Primes, diffLog K p

/-- Adelic approximation cost threshold matching Place.API.adelicCost. -/
def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + Real.log (Module.finrank ℚ K : ℝ)) ^ 2 + rdLog K

/-- Radius divisor: cofinite, valuation-consistent, realized log-norm bounds. -/
structure Divisor (K : Type*) [Field K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v : Place K in Filter.cofinite, val v = 0
  consistent : ∀ {v w : Place K}, v.abs = w.abs → val v = val w
  realized : ∀ v : FinPlace K,
    letI : Fact v.1.val.Prime := ⟨v.1.property⟩
    ∃ x : K, ‖v.2 x‖ = Real.exp (val (.fin v))

/-- Degree of a radius divisor normalized by [K : Q]. -/
def Divisor.deg {K : Type*} [Field K] [NumberField K] (a : Divisor K) : ℝ :=
  psum a.val

/-- Cost predicate: x is bounded by exp(a v) at every place v. -/
def Divisor.Cost {K : Type*} [Field K] (a : Divisor K) (x : K) : Prop :=
  ∀ v : Place K, v.abs x ≤ Real.exp (a.val v)

/-- Local-global PlaceAPI interface matching OAI.NumberTheory.RankCircuits.Place.API. -/
class PlaceAPI : Prop where
  approx : ∀ {K : Type} [Field K] [NumberField K] (a : Divisor K),
    adelicCost K ≤ a.deg →
    ∀ (b : Place K → K),
    (∀ᶠ v in Filter.cofinite, b v = 0) →
    (∀ {v w : Place K}, v.abs = w.abs → b v = b w) →
    ∃ x : K, x ≠ 0 ∧ ∀ v : Place K, v.abs (x - b v) ≤ Real.exp (a.val v)
  unram_iff : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p),
    Unram K p ↔ ∀ σ : Gal(K/ℚ), IsInertia v σ → σ = 1
  unram_norm : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes}, Unram K p → ∀ (v : FinEmb K p) {x : K},
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v x‖ < 1 → ‖v x‖ ≤ (p.val : ℝ)⁻¹
  exists_split : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    ∃ p : Nat.Primes, n < p.val ∧
      letI : Fact p.val.Prime := ⟨p.property⟩
      ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
        ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1

/-- Sweet-spot target 9 (Place.Divisor, Product Formula, Local Discriminant,
and conditional PlaceAPI numerator-denominator bound). -/
def PlaceDivisorAndApiProp : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (p : Nat.Primes),
    0 ≤ diffLog K p ∧ (Unram K p → diffLog K p = 0)) ∧
  (∀ (K : Type) [Field K] [NumberField K],
    ∀ᶠ p : Nat.Primes in Filter.cofinite, Unram K p) ∧
  (∀ (q : ℚ),
    Real.log |(q : ℝ)| + ∑ᶠ p : Nat.Primes,
      (letI : Fact p.val.Prime := ⟨p.property⟩
       Real.log ‖(q : Cp p)‖) = 0) ∧
  (∀ (K : Type) [Field K] [NumberField K] (a b : Divisor K),
    ∃ c : Divisor K, ∀ v : Place K, c.val v = a.val v + b.val v) ∧
  (∀ (K : Type) [Field K] [NumberField K] [PlaceAPI] (x : K),
    ∃ a b : 𝓞 K, b ≠ 0 ∧ (a : K) = (b : K) * x ∧
      (∀ σ : Arch K, ‖σ (a : K)‖ ≤ Real.exp (ht x + adelicCost K)) ∧
      (∀ σ : Arch K, ‖σ (b : K)‖ ≤ Real.exp (ht x + adelicCost K)))

end Conjectures.Bsd.RcCoreP331V1.PlaceCore
