import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ClosureShaAvImpossibleV1

/-!
Wave 1 (part 2/2) of verbatim `OAI` signature port `ClosureShaInitialV2`
(carrier prime 619): `Place.Frobenius`, `Place.Basic`, `Place.Divisor`,
`Analytic.Hartley`, `Place.API`, and `Analytic.PNT`.

DEFEC-ANCHORED directly onto merged `ClosureShaAvCoarseV1` and
`ClosureShaAvInitialBaseV1` via `abbrev` / direct re-export:
- Zero duplicate `Cp`, `Arch`, `FinEmb`, `FinPlace`, `Place`, or `PNT.Effective`.
- Every `PlaceAPI`, `Divisor`, `Unram`, `IsInertia`, `IsFrobenius`, `frobeniusAt`,
  `diffLog`, `rdLog`, and `adelicCost` field matches upstream `OAI` verbatim.
- Zero custom tactics, zero custom sugar, zero proof bloat.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/Place/{Frobenius,Height,Basic,Product,Divisor,API}.lean
- OAI/NumberTheory/RankCircuits/Analytic/{Hartley,PNT}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W1

open NumberField Module Filter Real

/-! ## 1. Direct Re-Exports of `Place` and `PNT` from `ClosureShaAvInitialBaseV1` -/

abbrev Cp (p : Nat.Primes) : Type :=
  Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Cp p

abbrev Arch (K : Type*) [Field K] :=
  Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Arch K

abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) :=
  Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.FinEmb K p

abbrev FinPlace (K : Type*) [Field K] :=
  Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.FinPlace K

abbrev Place (K : Type*) [Field K] :=
  Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Place K

abbrev Place.arch {K : Type*} [Field K] :=
  @Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Place.arch K _

abbrev Place.fin {K : Type*} [Field K] :=
  @Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Place.fin K _

abbrev Place.abs {K : Type*} [Field K] (v : Place K) : AbsoluteValue K ℝ :=
  Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Place.abs v

/-- Normalized sum over all places (verbatim `Place.Height.psum`). -/
def psum {K : Type*} [Field K] [NumberField K] (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / finrank ℚ K

/-- Absolute logarithmic height (verbatim `Place.Height.ht`). -/
def ht {K : Type*} [Field K] [NumberField K] (x : K) : ℝ :=
  psum (fun v => Real.posLog (v.abs x))

/-! ## 2. Frobenius, Inertia, and Discriminant Logs (`Place/Frobenius.lean`, `Analytic/Hartley.lean`) -/

/-- Unramified at `p` (verbatim `Place.Frobenius.Unram`). -/
def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

/-- Inertia element predicate at finite embedding `v` (verbatim `Place.Frobenius.IsInertia`). -/
def IsInertia {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

/-- Frobenius element predicate at finite embedding `v` (verbatim `Place.Frobenius.IsFrobenius`). -/
def IsFrobenius {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

/-- Lift of Frobenius in the Galois case (verbatim `Place.Frobenius.frobeniusAt`). -/
def frobeniusAt {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

/-- Local contribution to log-root discriminant (verbatim `Place.Frobenius.diffLog`). -/
def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  -Real.log ‖(discr K : Cp p)‖ / finrank ℚ K

/-- Log-root discriminant (verbatim `Analytic.Hartley.rdLog`). -/
def rdLog (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K

/-- Hartley real coordinate at an archimedean embedding (verbatim `Analytic.Hartley.hart`). -/
def hart {K : Type*} [Field K] (σ : Arch K) : K →+ ℝ where
  toFun x := (σ x).re + (σ x).im
  map_zero' := by simp
  map_add' := by intros; simp; ring

/-! ## 3. Arakelov Divisors (`Place/Divisor.lean`) -/

/-- Radius data: allowed log-norms indexed by places (verbatim `Place.Divisor`). -/
structure Divisor (K : Type*) [Field K] where
  val : Place K → ℝ
  cofinite : ∀ᶠ v in cofinite, val v = 0
  consistent : ∀ {v w : Place K}, v.abs = w.abs → val v = val w
  realized : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖ = Real.exp (val (Place.fin v))

/-- Normalized degree of a divisor (verbatim `Place.Divisor.deg`). -/
def Divisor.deg {K : Type*} [Field K] [NumberField K] (a : Divisor K) : ℝ :=
  psum a.val

/-- Norm constraint induced by a divisor (verbatim `Place.Divisor.Cost`). -/
def Divisor.Cost {K : Type*} [Field K] (a : Divisor K) (x : K) : Prop :=
  ∀ v : Place K, v.abs x ≤ Real.exp (a.val v)

/-! ## 4. Adelic Approximation & Local-Field API (`Place/API.lean`) -/

/-- Adelic approximation cost threshold (verbatim `Place.API.adelicCost`). -/
def adelicCost (K : Type*) [Field K] [NumberField K] : ℝ :=
  100 * (1 + Real.log (finrank ℚ K)) ^ 2 + rdLog K

/-- Complete verbatim `OAI.NumberTheory.RankCircuits.PlaceAPI`. -/
class PlaceAPI : Prop where
  approx : ∀ {K : Type} [Field K] [NumberField K] (a : Divisor K),
    adelicCost K ≤ a.deg →
    ∀ (b : Place K → K), (∀ᶠ v in cofinite, b v = 0) →
    (∀ {v w : Place K}, v.abs = w.abs → b v = b w) →
    ∃ x : K, x ≠ 0 ∧ ∀ v : Place K, v.abs (x - b v) ≤ Real.exp (a.val v)
  unram_iff : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p),
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1
  unram_norm : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes}, Unram K p → ∀ (v : FinEmb K p) {x : K},
    ‖v x‖ < 1 → ‖v x‖ ≤ (p.val : ℝ)⁻¹
  frobeniusAt_spec : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p),
    IsFrobenius v (frobeniusAt v)
  eq_frobeniusAt : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes}, Unram K p → ∀ (v : FinEmb K p) {σ},
    IsFrobenius v σ → σ = frobeniusAt v
  frobeniusAt_norm : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} (v : FinEmb K p) (x : K),
    ‖v (frobeniusAt v x)‖ = ‖v x‖
  diffLog_le : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes),
    diffLog K p ≤ Real.log p.val - Real.log ‖(finrank ℚ K : Cp p)‖
  rdLog_le : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (s : Finset Nat.Primes), (∀ p, p ∉ s → Unram K p) →
    rdLog K ≤ Real.log (finrank ℚ K) + ∑ p ∈ s, Real.log p.val
  exists_split : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1

/-! ## 5. Direct Re-Exports of Effective PNT (`Analytic/PNT.lean`) -/

abbrev PNTBasic : Prop :=
  Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.Basic

abbrev PNTEffective : Prop :=
  Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PNT.Effective

end Conjectures.Bsd.ShaInitialV2.W1
