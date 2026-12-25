import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerWaveBV1.M01C14MixInterfaces

/-!
Pure signature-only interfaces for Wave B Part 2 (`C15.Propagation`, `C14.Compare`,
`C15.Support`, `C15.Endpoint/{Axis,Rectangle,Splitting,Descent,Combine}`, and
`C15.StageProof`), strictly disjoint from Wave A (`p277`: `C07.Stage`, `C08.SplitSpine`,
`C06.Stage`).

Reuses `Conjectures.Bsd.ClosureExportRadcomMegaC14C15` verbatim (including non-vacuous
`Book2Keep.Bookable2`) with zero duplicate shadow declarations and zero proof bodies.

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- `OAI/NumberTheory/BSD/RADCOM/C15/Propagation.lean` and `C15/Propagation/*.lean`
- `OAI/NumberTheory/BSD/RADCOM/C14/Compare/*.lean`
- `OAI/NumberTheory/BSD/RADCOM/C15/{Support,Align*,Found,Ranging,SumCut,Tick,ExcludedPrime,PrimeTest,SectionEval,SmallPolynomial}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C15/Endpoint/{Axis,Patch,Rectangle,Geometry,Splitting,Desk,Descent,Combine,Independence}.lean`
- `OAI/NumberTheory/BSD/RADCOM/C15/StageProof.lean`
-/

noncomputable section

namespace Conjectures.Bsd.LowerWaveBV1

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15

/-! ## Task 5: Propagation Mesh (`C15/Propagation.lean`, `C15/Propagation/*.lean`) -/

/-- Mesh/initial-segment/rectangle spread contract yielding aligned `Mix.Found` cut sequences. -/
class PropagationMeshTheory : Prop where
  spread_found {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [Coh.Zonal W]
    (gs : GaugeSpec T.E) (M : Mix T W a)
    [Mix.Laws M] [Mix.Action M gs] [Mix.Energy M] [Mix.Transfer M gs] [Mix.Restores M] :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
      ∀ {v : W.Place}, v.weight = 1 → v.Extended →
      ∀ {c : ℚ} {r f k l h : Mix.Post a},
        List.Pairwise Mix.Post.Twin [r, f, k, l, h] →
        M.Returns gs v R c r → Nonempty (M.Found gs v R c f k l h)

/-- Zero-gap glue proposition yielding `MegaC14C15.Mix.PropagationThm`. -/
def GluePropagationThm : Prop :=
  ∀ [PropagationMeshTheory], Mix.PropagationThm

/-! ## Task 6: Twin-Post Comparison Beams (`C14/Compare/*.lean`) -/

/-- Beam/pairing contract producing comparison hits at cofinitely many primes. -/
class CompareBeamTheory : Prop where
  comparable_twins {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
    (Ps : GoodSet) [Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
    (M : Mix T W a) [Mix.Core M gs hd bm] [Mix.Energy M]
    [Mix.Transfer M gs] [Mix.Translates gs M Ps] :
    C15.Final T W Ps a →
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ p ∈ Ps, ∀ (c : ℚ) {l h : Mix.Post a}, l.Twin h →
      M.Comparable gs (W.place (some p)) R c l h

/-- Zero-gap glue proposition yielding `MegaC14C15.Mix.ComparisonThm`. -/
def GlueComparisonThm : Prop :=
  ∀ [CompareBeamTheory], Mix.ComparisonThm

/-! ## Task 7: Support Alignment (`C15/{Support,Align*,Found,Ranging,SumCut,Tick,...}.lean`) -/

/-- Rational coordinate-label stabilization from `Comparable` + `Propagated` cuts. -/
class SupportAlignTheory : Prop where
  supported_of_comparable_propagated {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coh.Coords W] [W.TorComplete] [W.Scaled]
    (Ps : GoodSet) [Coh.RRegular W Ps]
    {a : ℕ} (gs : GaugeSpec T.E) (hd : HorizontalData W T.E) (bm : BaseMultSpec T)
    (M : Mix T W a) [Mix.Core M gs hd bm] [Mix.Energy M]
    [Mix.Transfer M gs] [Mix.Translates gs M Ps]
    {v : W.Place} {R : ℝ} {c : ℚ} {f k l h : Mix.Post a} :
    C15.Final T W Ps a → 0 < R → l.Apart h →
    M.Comparable gs v R c l h →
    M.Propagated gs v R c f k l h →
    M.SupportedAt gs f R c

/-- Zero-gap glue proposition yielding `MegaC14C15.Mix.SupportThm`. -/
def GlueSupportThm : Prop :=
  ∀ [SupportAlignTheory], Mix.SupportThm

/-! ## Task 8: Endpoint Split, Descent & Track Independence (`C15/Endpoint/*.lean`) -/

/-- Complete Endpoint geometric/algebraic bundle matching `C15/Endpoint/*.lean`. -/
class EndpointSplitDescentBundle : Prop where
  rectangle : Endpoint.Rectangle
  axisPatch : Endpoint.AxisPatch
  splitting : Endpoint.Splitting
  descent : Endpoint.Descent

/-- Zero-gap glue proposition matching `C15/Endpoint/Combine.lean` yielding
`MegaC14C15.Mix.Independence`. -/
def GlueEndpointIndependence : Prop :=
  ∀ [Sheet.BackAPI] [Arithmetic] [EndpointSplitDescentBundle],
    Mix.Independence

/-! ## Task 9: Non-Vacuous `C15.Stage` Assembly (`C15/StageProof.lean`) -/

/-- Exact zero-gap glue proposition mirroring `C15/StageProof.lean` over the 6 pillar
classes (`RestorationThm`, `ReturnsThm`, `PropagationThm`, `ComparisonThm`, `SupportThm`,
`Independence`) using non-vacuous `Book2Keep.Bookable2`. -/
def GlueC15Stage : Prop :=
  ∀ [Mix.RestorationThm] [Mix.ReturnsThm] [Mix.PropagationThm]
    [Mix.ComparisonThm] [Mix.SupportThm] [Mix.Independence],
    C15.Stage

/-- End-to-end Wave B composition proposition from Tasks 1, 4, 5, 6, 7, and 8 directly
to `MegaC14C15.C15.Stage`. -/
def GlueWaveBToC15Stage : Prop :=
  ∀ [Sheet.BackAPI] [Arithmetic] [RestorationCore] [SimultaneousReturnsTheory]
    [PropagationMeshTheory] [CompareBeamTheory] [SupportAlignTheory]
    [EndpointSplitDescentBundle],
    C15.Stage

end Conjectures.Bsd.LowerWaveBV1
