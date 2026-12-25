import Mathlib
import Conjectures.Bsd.ClosureBridgeLowerMega

/-!
Pure signature-only interfaces for `RADCOM/ShortBridge`, `RADCOM/Rank/FMeet`,
and `RADCOM/Orthogonal` (zero overlap with existing 50 Lower sweet-spot tasks).

Reuses verbatim `ClosureBridgeLowerMega` (`BridgeLowerMega.{weier,TrackQuadDatum,
PortShortTrackData,SpineLowerShort,RankUpperRational,RankLowerRational,IsLFunction,pointRank}`).
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.LowerSeedBridgeV1.Core

open Set Topology
open scoped BigOperators
open Conjectures.Bsd.BridgeLowerMega

/-- Finite meet starting from `x` over a finite set `s` (OAI RADCOM/Rank/FMeet.lean). -/
def fmeet {ι L : Type*} [SemilatticeInf L] (x : L) (s : Finset ι) (f : ι → L) : L :=
  s.fold (· ⊓ ·) x f

/-- Operator coercion for linear isometry equivalences (OAI RADCOM/Orthogonal.lean). -/
def orthoOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V := g

/-- Public task 1 (OAI RADCOM/ShortBridge.lean): torsion-free independence equivalence,
construction of zero-threshold `TrackQuadDatum` from linear independence, and
exact short-curve order-to-rank reduction. -/
def LsTorsionIndepBridge : Prop :=
  (∀ {G ι : Type*} [AddCommGroup G] [Fintype ι] (p : ι → G),
    (∀ v : ι → ℤ, IsOfFinAddOrder (∑ i : ι, v i • p i) → v = 0) ↔
      LinearIndependent ℤ p) ∧
  (∀ {a b : ℤ} {k : ℕ} (P : Fin k → (weier a b).toAffine.Point),
    (∀ v : Fin k → ℤ, (∑ i : Fin k, v i • P i) = 0 → v = 0) →
    TrackQuadDatum a b k) ∧
  (∀ {G H ι : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype ι]
    (e : G ≃+ H) (p : ι → G),
    LinearIndependent ℤ p → LinearIndependent ℤ (e ∘ p))

/-- Public task 2 (OAI RADCOM/Rank/FMeet.lean): finite-meet lattice algebra
(`le_fmeet_iff`, `fmeet_mono`, `fmeet_subset`, `fmeet_union`, `fmeet_inf_fmeet`,
`fmeet_eq_inf'`, `fmeet_top`). -/
def LsFMeetLatticeLaws : Prop :=
  (∀ {ι L : Type*} [SemilatticeInf L] (x y : L) (s : Finset ι) (f : ι → L),
    y ≤ fmeet x s f ↔ y ≤ x ∧ ∀ j ∈ s, y ≤ f j) ∧
  (∀ {ι L : Type*} [SemilatticeInf L] (x y : L) (s : Finset ι) (f g : ι → L),
    x ≤ y → (∀ j ∈ s, f j ≤ g j) → fmeet x s f ≤ fmeet y s g) ∧
  (∀ {ι L : Type*} [SemilatticeInf L] (x : L) (s t : Finset ι) (f : ι → L),
    s ⊆ t → fmeet x t f ≤ fmeet x s f) ∧
  (∀ {ι L : Type*} [SemilatticeInf L] [DecidableEq ι] (x : L) (s t : Finset ι) (f : ι → L),
    fmeet x (s ∪ t) f = fmeet x s f ⊓ fmeet x t f) ∧
  (∀ {ι L : Type*} [SemilatticeInf L] (x y : L) (s : Finset ι) (f g : ι → L),
    fmeet x s f ⊓ fmeet y s g = fmeet (x ⊓ y) s (fun i => f i ⊓ g i)) ∧
  (∀ {ι L : Type*} [SemilatticeInf L] [OrderTop L] (s : Finset ι) (f : ι → L),
    fmeet ⊤ s f = s.inf f)

/-- Public task 3 (OAI RADCOM/Orthogonal.lean): injectivity, closed-range
characterization, compactness of the orthogonal group `range orthoOp`, and
closed-graph continuity lemma for compact codomains. -/
def LsOrthoCompactGroup : Prop :=
  (∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V],
    Function.Injective (orthoOp (V := V))) ∧
  (∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    IsClosed (Set.range (orthoOp (V := V)))) ∧
  (∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    IsCompact (Set.range (orthoOp (V := V)))) ∧
  (∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (f : X → Y), IsClosed {p : X × Y | p.2 = f p.1} → Continuous f)

end Conjectures.Bsd.LowerSeedBridgeV1.Core
