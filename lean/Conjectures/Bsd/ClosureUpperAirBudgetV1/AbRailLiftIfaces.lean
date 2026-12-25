import Mathlib
import Conjectures.Bsd.ClosureDotPort02.AssemblyVaneCore
import Conjectures.Bsd.ClosureDotPort02.AssemblyPaint
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout

/-!
Pure signature-only rail lifting and vane moment interfaces for WeakBSD Upper Bound
(AirBudgetProducerProp / OAI Assembly/{Vane,Mixing,Shell,Lift}.lean).

Reuses verbatim already-merged `axis`, `Vane`, `Return`, `Strip`, `Recipe` from
`ClosureDotPort02.{AssemblyVaneCore,AssemblyPaint,AssemblyLayout}` and canonical
`SeedTests.Window.{Rail,RailPoint,gauss,railShift}`.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirBudgetV1.RailLift

open Filter Real MeasureTheory
open scoped Topology
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly

/-- Positive linear functional on bounded real functions (OAI Assembly/Mixing.lean). -/
structure Span (I : Type*) where
  eval : (I → ℝ) →ₗ[ℝ] ℝ
  pos : ∀ (f : I → ℝ) (C : ℝ), (∀ i, 0 ≤ f i ∧ f i ≤ C) → 0 ≤ eval f

/-- Total mass of a positive linear functional (OAI Assembly/Mixing.lean). -/
def Span.mass {I : Type*} (M : Span I) : ℝ :=
  M.eval (fun _ => 1)

/-- Rail measure on a fundamental period `(0, d]` (OAI Assembly/Shell.lean). -/
structure Shell (d θ : ℝ) where
  μ : Measure RailPoint
  finite : IsFiniteMeasure μ
  law : ∀ n : ℤ,
    MeasurePreserving (fun z : RailPoint => (z.1, axis θ n z.2)) μ
      ((volume.restrict (Set.Ioc 0 d)).prod gauss)

/-- Vane distribution over a shell with Lebesgue positional marginals (OAI Assembly/Shell.lean). -/
structure Dust (I : Type*) (d θ : ℝ) where
  pos : I → ℝ
  range : ∀ i : I, pos i ∈ Set.Icc 0 d
  wind : I → Vane θ
  avg : Span I
  position : ∀ f : ℝ → ℝ, Continuous f →
    avg.eval (f ∘ pos) = ∫ x in Set.Ioc 0 d, f x

/-- Fiberwise expectation over a dust cell (OAI Assembly/Shell.lean). -/
def Dust.sample {I : Type*} {d θ : ℝ} (B : Dust I d θ) (f : RailPoint → ℝ) (i : I) : ℝ :=
  ∫ z, f (B.pos i, z) ∂(B.wind i).μ

/-- Blending predicate linking a shell to its dust average (OAI Assembly/Shell.lean). -/
def Dust.Blended {I : Type*} {d θ : ℝ} (B : Dust I d θ) (S : Shell d θ) : Prop :=
  ∀ (f : RailPoint → ℝ), Continuous f → ∀ (C : ℝ), (∀ z, |f z| ≤ C) →
    ∫ z, f z ∂S.μ = B.avg.eval (B.sample f)

/-- Fundamental period slice `(n * d, n * d + d]` (OAI Assembly/Lift.lean). -/
def stretch (d : ℝ) (n : ℤ) : Set ℝ :=
  Set.Ioc (n * d) (n * d + d)

/-- Public task 5 (OAI Assembly/Vane.lean): Gaussian vane even-step covariance identity
and paired-echo paint `L²` bound over merged `Assembly.Vane`, `Return`, `Strip`, `Recipe`. -/
def AbVaneEchoPaint : Prop :=
  (∀ (θ : ℝ) (R : Vane θ) (m n : ℤ) (ζ : ℝ),
    Integrable (fun z => (axis θ n z + ζ * axis θ m z) ^ 2) R.μ) ∧
  (∀ (θ : ℝ) (R : Vane θ) (n : ℤ) (k : ℕ) (ζ : ℝ), (ζ = 1 ∨ ζ = -1) →
    ∫ z, (axis θ n z + ζ * axis θ (n - 2 * k) z) ^ 2 ∂R.μ =
      4 * (1 + ζ * Real.cos (2 * k * θ))) ∧
  (∀ (e : Return) (q r : Strip), e.Pair q r →
    ∀ (d : Recipe) (θ : Nat.Primes → ℝ) (R : Vane (θ e.p))
      (x : ℝ), q.x ≤ x → ∀ (n : ℤ) (i u : ℝ), |i| ≤ 1 → |u| ≤ 1 →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) * q.D d = t * r.D d →
      ∫ z, ((1 - t) * q.paint d i u x (axis (θ e.p) n z) +
            t * r.paint d i u (x - e.gap) (axis (θ e.p) (n - 2 * e.k) z)) ^ 2 ∂R.μ ≤
        (8 * min (q.D d) (r.D d) * e.error d θ) ^ 2)

/-- Public task 6 (OAI Assembly/Mixing.lean): RMK finite representing measure
for any uniformly first-moment bounded family of probability measures against `Span`. -/
def AbSpanMixture : Prop :=
  ∀ (I : Type*) (M : Span I)
    (E : Type*) [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : I → Measure E) [∀ i, IsProbabilityMeasure (μ i)] (K : ℝ),
    (∀ i, Integrable (fun z => ‖z‖) (μ i)) →
    (∀ i, ∫ z, ‖z‖ ∂μ i ≤ K) →
    ∃ ν : Measure E, IsFiniteMeasure ν ∧
      ∀ (f : E → ℝ), Continuous f → ∀ (C : ℝ), (∀ z, |f z| ≤ C) →
        ∫ z, f z ∂ν = M.eval (fun i => ∫ z, f z ∂μ i)

/-- Public task 7 (OAI Assembly/Shell.lean): existence of a blended shell for any
dust family with `sin θ ≠ 0` and one-sided open-interval integral domination. -/
def AbShellBlendedDust : Prop :=
  (∀ (I : Type*) (d θ : ℝ) (B : Dust I d θ), Real.sin θ ≠ 0 →
    ∃ S : Shell d θ, B.Blended S) ∧
  (∀ (I : Type*) (d θ : ℝ) (B : Dust I d θ) (S : Shell d θ), B.Blended S →
    ∀ (a b : ℝ) (f : RailPoint → ℝ), Continuous f →
      ∀ C : ℝ, (∀ z, z.1 ∈ Set.Ioo a b → |f z| ≤ C) →
      ∀ (A : I → ℝ) (K : ℝ), (∀ i, 0 ≤ A i ∧ A i ≤ K) →
      (∀ i, B.pos i ∈ Set.Ioo a b → B.sample f i ≤ A i) →
      ∫ z in Prod.fst ⁻¹' Set.Ioo a b, f z ∂S.μ ≤ B.avg.eval A)

/-- Public task 8 (OAI Assembly/Lift.lean): period tiling uniqueness/disjointness,
lifting a local `Shell d θ` to a shift-invariant `SeedTests.Window.Rail d θ`,
and one-sided strip domination on the lifted rail. -/
def AbRailLiftDominate : Prop :=
  (∀ (d : ℝ), 0 < d → ∀ x : ℝ, ∃! n : ℤ, x ∈ stretch d n) ∧
  (∀ (d : ℝ), 0 < d → Pairwise (Function.onFun Disjoint (stretch d))) ∧
  (∀ (d θ : ℝ), 0 < d → ∀ (S : Shell d θ),
    ∃ R : Rail d θ,
      ∀ (n : ℤ) (J : Set ℝ), MeasurableSet J → J ⊆ stretch d n →
        (S.μ.map (railShift (n * d) (n * θ))).restrict (Prod.fst ⁻¹' J) = R.strip J) ∧
  (∀ (I : Type*) (d θ : ℝ), 0 < d → ∀ (B : Dust I d θ) (S : Shell d θ), B.Blended S →
    ∃ R : Rail d θ,
      ∀ (n : ℤ) (a b : ℝ), Set.Ioc a b ⊆ stretch d n →
      ∀ (f : RailPoint → ℝ), Continuous f →
      ∀ C : ℝ, (∀ z, z.1 ∈ Set.Ioo a b → |f z| ≤ C) →
      ∀ (A : I → ℝ) (K : ℝ), (∀ i, 0 ≤ A i ∧ A i ≤ K) →
      (∀ i, B.pos i + n * d ∈ Set.Ioo a b →
        B.sample (f ∘ railShift (n * d) (n * θ)) i ≤ A i) →
      ∫ z, f z ∂R.strip (Set.Ioc a b) ≤ B.avg.eval A)

end Conjectures.Bsd.UpperAirBudgetV1.RailLift
