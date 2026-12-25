import Mathlib

/-!
Pure signature-only interfaces for `RADCOM/WeakLimit`, `RADCOM/Selector`,
and `RADCOM/Hub/GoodUF` (zero overlap with existing 50 Lower sweet-spot tasks).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.LowerSeedBridgeV1.Models

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- Finite-measure weak-limit convergence on bounded continuous functions
(OAI RADCOM/WeakLimit/Portmanteau.lean). -/
def WeakTendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μs : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ f : BoundedContinuousFunction X ℝ,
    Tendsto (fun n => ∫ x, f x ∂μs n) atTop (𝓝 (∫ x, f x ∂μ))

/-- Abstract additive length function on a semilattice with bottom
(OAI RADCOM/Selector/Length.lean). -/
structure LengthModel (L : Type*) [SemilatticeInf L] [OrderBot L] where
  len : L → ℝ
  nonneg : ∀ x : L, 0 ≤ len x
  bot_zero : len ⊥ = 0
  mono : ∀ x y : L, x ≤ y → len x ≤ len y

/-- Non-principal ultrafilter predicate on `ℕ` (OAI RADCOM/Hub/GoodUF.lean). -/
def FreeNatUF (U : Ultrafilter ℕ) : Prop :=
  U.toFilter ≤ cofinite

/-- Public task 4 (OAI RADCOM/WeakLimit/{Defs,Portmanteau}.lean): uniqueness of
weak-limit expectation values, total-mass convergence, constant-sequence limit,
and closed-set `limsup` Portmanteau bound via bounded Lipschitz cutoffs. -/
def LsWeakLimitPortmanteau : Prop :=
  (∀ {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ], WeakTendsto (fun _ => μ) μ) ∧
  (∀ {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μs : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ],
    WeakTendsto μs μ →
    Tendsto (fun n => (μs n).real Set.univ) atTop (𝓝 (μ.real Set.univ))) ∧
  (∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μs : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ],
    WeakTendsto μs μ →
    ∀ C : Set X, IsClosed C →
      limsup (fun n => (μs n).real C) atTop ≤ μ.real C)

/-- Public task 5 (OAI RADCOM/Selector/{Length,Finite,Glue}.lean): finite selector
minimum attainment, monotone gluing over finite chains, and length-gap bounds. -/
def LsSelectorLengthGlue : Prop :=
  (∀ {L : Type*} [SemilatticeInf L] [OrderBot L] (M : LengthModel L)
    (s : Finset L), s.Nonempty →
    ∃ x ∈ s, ∀ y ∈ s, M.len x ≤ M.len y) ∧
  (∀ {L : Type*} [SemilatticeInf L] [OrderBot L] (M : LengthModel L)
    (x y : L), x ≤ y → 0 ≤ M.len y - M.len x) ∧
  (∀ {α : Type*} (s : Finset α) (c : α → ℕ → Prop),
    (∀ a ∈ s, ∀ m n, m ≤ n → c a m → c a n) →
    (∀ a ∈ s, ∃ n, c a n) →
    ∃ N : ℕ, ∀ a ∈ s, c a N) ∧
  (∀ {α β : Type*} [LinearOrder α] (f : ℕ → α → β),
    (∀ m n, m ≤ n → ∀ x, f m x = f n x) →
    ∀ m n x, f m x = f n x)

/-- Public task 6 (OAI RADCOM/Hub/GoodUF.lean): existence of a non-principal
ultrafilter on `ℕ`, characterization via infinite sets, finite-intersection
closure, and countable-decreasing-chain diagonalization. -/
def LsGoodUltrafilter : Prop :=
  (∃ U : Ultrafilter ℕ, FreeNatUF U) ∧
  (∀ (U : Ultrafilter ℕ), FreeNatUF U ↔ ∀ s : Set ℕ, s.Finite → sᶜ ∈ U) ∧
  (∀ (U : Ultrafilter ℕ) (s : Finset (Set ℕ)),
    (∀ t ∈ s, t ∈ U) → (⋂ t ∈ s, t) ∈ U) ∧
  (∀ (A : ℕ → Set ℕ), (∀ n, A (n + 1) ⊆ A n) → (∀ n, (A n).Infinite) →
    ∃ B : Set ℕ, B.Infinite ∧ ∀ n, (B \ A n).Finite)

end Conjectures.Bsd.LowerSeedBridgeV1.Models
