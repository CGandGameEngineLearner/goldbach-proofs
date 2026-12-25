import Mathlib
import Conjectures.Bsd.ClosureBridgeLowerMega
import Conjectures.Bsd.ClosureLowerMixFixV1
import Conjectures.Bsd.ClosureLowerHorizEndFixV1
import Conjectures.Bsd.ClosureLowerWavebMixLeavesV1

/-!
Pure signature-only interfaces for the final `RankLower` → `WeakBSD` Direct Track
shortcut layer (`p509`), zero shadow definitions:
- `ShortCurvePointAdapterProp` (reuses `BridgeLowerMega.ShortCurvePointAdapter`)
- `HorizRealizeContract` (reuses `LowerHorizEndFixV1.HorizontalRealization`, `HorizontalAPIFixed`)
- `EndpointCombineToIndependenceAt` (`C15/Endpoint/Combine.lean` over `HasOver gs` + `HorizontalRealization`)
- `C14C15FinalInputsAt` and `FinalInputsAtToWeakBSD` (reuses `StageAt`, `GlueWaveBMixLeavesToStageAt`,
  `BridgeLowerMega.PortShortTrackData`, `BridgeLowerMega.HasOrder`, `BridgeLowerMega.TrackQuadDatum`)

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.LowerFinalInputsV1

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC04 (GoodSet)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.BridgeLowerMega
  (weier HasOrder TrackQuadDatum PortShortTrackData ShortCurvePointAdapter)
open Conjectures.Bsd.LowerMixFixV1 (BlockRestorationCoreFixed)
open Conjectures.Bsd.LowerHorizEndFixV1
  (HasOver HorizontalRealization HorizontalAPIFixed AxisPatchFixed
   EndpointSplitDescentFixed IndependenceAt StageAt C15StageAtGlue)
open Conjectures.Bsd.LowerWaveBMixLeavesV1
  (ReturnsCoreV2 PropagationMeshV2 CompareBeamV2 SupportAlignV2
   GlueWaveBMixLeavesToStageAt)

/-! ## 1. `ShortCurvePointAdapter` (`SeedEcTower.Curve.Point ℚ` → `(weier a b).toAffine.Point`) -/

/-- Public task 1 (`75 pt`): exact alias for `BridgeLowerMega.ShortCurvePointAdapter`. -/
def ShortCurvePointAdapterProp : Prop :=
  ShortCurvePointAdapter

/-! ## 2. Non-Vacuous `C04/Horizontal` Realization + Naturality (`C04/Horizontal/Core.lean`) -/

/-- Functoriality between two valid horizontal realizations along a coordinate map `F`. -/
structure HorizCompat {W V : Coh} [Coh.Coords W] [Coh.Coords V] {E : Curve}
    (hW : HorizontalRealization W E) (hV : HorizontalRealization V E)
    (F : W.Map V) [Coh.MapCoords F] : Prop where
  ob_horiz : ∀ {s A}, hmatPD A s → F.c.ob (hW.hd.horiz A) = hV.hd.horiz A
  arr_act : ∀ (gs : GaugeSpec E) (_ : HasOver gs) {s A B} {m : LitMult E},
    hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m →
    F.g.arr (hW.hd.act A B m) = hV.hd.act A B m

/-- Public task 2 (`85 pt`): non-vacuous `HorizontalRealization` extraction,
map-naturality unpacking, and explicit exclusion of the bogus `v.line 1 = 1`
instance that poisoned the 4 merged `ClosureMegaMix*` modules. -/
def HorizRealizeContract : Prop :=
  (HorizontalAPIFixed → ∀ (W : Coh) [Coh.Coords W] (E : Curve),
    ∃ hr : HorizontalRealization W E,
      hr.hd.horiz 0 = 1 ∧
      hr.hd.horiz ≠ (fun _ => (W.place none).line 1) ∧
      (∀ {s A}, hmatPD A s → W.Neutral (hr.hd.horiz A)) ∧
      (∀ {s A}, hmatPD A s → W.r (hr.hd.horiz A) = hmatDet (A.restr s))) ∧
  (∀ {W V : Coh} [Coh.Coords W] [Coh.Coords V] {E : Curve}
    (hW : HorizontalRealization W E) (hV : HorizontalRealization V E)
    (F : W.Map V) [Coh.MapCoords F],
    HorizCompat hW hV F →
    (∀ {s A}, hmatPD A s → F.c.ob (hW.hd.horiz A) = hV.hd.horiz A) ∧
    (∀ (gs : GaugeSpec E), HasOver gs → ∀ {s A B} {m : LitMult E},
      hmatPD A s → hmatPD B s → LitMult.Adm gs (B - A) m →
      F.g.arr (hW.hd.act A B m) = hV.hd.act A B m))

/-! ## 3. `C15/Endpoint/Combine.lean` → `IndependenceAt` -/

/-- Exact `Track.enough` ceiling inequality (`OAI/.../C15/Endpoint/Combine.lean:191-202`)
paired with the zero-gap reduction from `EndpointCombine` to `IndependenceAt`. -/
structure EndpointCombineFixed : Prop where
  independent_from_endpoint :
    ∀ [Sheet.BackAPI], EndpointSplitDescentFixed → IndependenceAt

/-- Public task 3 (`90 pt`): proves `Track.enough` ceiling arithmetic verbatim from
`C15/Endpoint/Combine.lean`, assembles `EndpointSplitDescentFixed`, and reduces
`EndpointCombineFixed` to `IndependenceAt`. -/
def EndpointCombineToIndependenceAt : Prop :=
  (∀ (a : ℕ) (R C : ℝ), 0 < a → 0 < R →
    ∀ᶠ N : ℕ in atTop, ∀ m : Fin a → ℕ, (∀ i, m i ≤ 2 * N) →
      (∑ i, R * (m i : ℝ)) + C < 10 * (a : ℝ) * R * (N : ℝ)) ∧
  (∀ [Sheet.BackAPI],
    Endpoint.Rectangle → AxisPatchFixed → Endpoint.Splitting → Endpoint.Descent →
    EndpointCombineFixed → IndependenceAt)

/-! ## 4. Non-Vacuous `C14C15FinalInputsAt` → `PortShortTrackData` -/

/-- Non-vacuous fixed-gauge mirror of `BridgeLowerMega.C14C15FinalInputs`,
replacing unconstrained `gs` and `HorizontalData` with `HasOver gs` and
`HorizontalRealization W T.E`. -/
structure C14C15FinalInputsAt (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ) : Prop where
  exists_final :
    ∃ (T : SeedEcTower.Tower) (_ : T.Laws) (_ : T.Levels) (_ : T.Bridge),
      T.E = ⟨a, b, h⟩ ∧
      ∃ (W : Coh) (_ : MegaC14C15.Coh.Coords W) (_ : W.TorComplete) (_ : W.Scaled)
        (Ps : GoodSet) (_ : MegaC14C15.Coh.RRegular W Ps)
        (gs : GaugeSpec T.E) (_ : HasOver gs) (hr : HorizontalRealization W T.E)
        (bm : BaseMultSpec T) (M : Mix T W k)
        (_ : Mix.Core M gs hr.hd bm) (_ : Mix.Energy M)
        (_ : Mix.Transfer M gs) (_ : Mix.Translates gs M Ps),
        C15.Final T W Ps k

/-- Public task 4 (`85 pt`): mirrors `BridgeLowerMegaToTrack.lean` verbatim over
non-vacuous `StageAt` and `C14C15FinalInputsAt`, and composes `p461` + `p487` +
`p499` + `p509` directly to `PortShortTrackData`. -/
def FinalInputsAtToWeakBSD : Prop :=
  (StageAt →
    (∀ (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ),
      0 < k → HasOrder a b k → C14C15FinalInputsAt a b h k) →
    ShortCurvePointAdapter →
    PortShortTrackData) ∧
  (ReturnsCoreV2 → PropagationMeshV2 → CompareBeamV2 → SupportAlignV2 →
    IndependenceAt → BlockRestorationCoreFixed → C15StageAtGlue →
    GlueWaveBMixLeavesToStageAt →
    (∀ (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ),
      0 < k → HasOrder a b k → C14C15FinalInputsAt a b h k) →
    ShortCurvePointAdapter →
    PortShortTrackData)

end Conjectures.Bsd.LowerFinalInputsV1
