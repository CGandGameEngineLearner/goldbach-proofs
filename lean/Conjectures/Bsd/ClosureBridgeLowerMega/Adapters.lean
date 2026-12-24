import Mathlib
import Conjectures.Bsd.ClosureBridgeLowerMega.FrozenTargets
import Conjectures.Bsd.ClosureBridgeLowerMega.C07C08Interface
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp

/-!
Bundle records and minimal explicit cross-Mega adapters mapping each merged RADCOM Mega
pack's actual exported targets into the next stage's actual required inputs, mirroring
`OAI/NumberTheory/BSD/RADCOM/Hub/Spine.lean` and `C15/StageProof.lean` (Apache-2.0,
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2).
-/

noncomputable section

namespace Conjectures.Bsd.BridgeLowerMega

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 (GoodSet EvalTheory)
open Conjectures.Bsd.SeedC07 (QGroup Rotation PhaseRF)
open Conjectures.Bsd.RadcomC06Faithful (SatTheory RestrictionTheory RRegular PacketRF CurveGood R)
open Conjectures.Bsd.RadcomMegaC04C06
  (Coords Wide neutralSheet TestsGood TestsTagged PacketRFFull PacketRFMarked)
open Conjectures.Bsd.TowerUnified (Tests MarkMap)
open Filter

/-! ## 1. Merged Mega Pack Target Bundles -/

/-- Foundation classes from `ClosureExportRadcomMegaEcMrp`. -/
structure MegaEcMrpCoreBundle : Prop where
  qmatField : MegaEcMrp.QMat.FieldLaws
  qmatRank : MegaEcMrp.QMat.RankTheory
  hmat : MegaEcMrp.HMat.HMatTheory
  region : MegaEcMrp.HMat.Region.AnalysisStage
  pressure : MegaEcMrp.Pressure.TensorPressureTheory
  rr : MegaEcMrp.Curve.RR
  frame : MegaEcMrp.Curve.FrameAPI
  metricPeak : MegaEcMrp.Curve.MetricPeakStage
  jetPencil : MegaEcMrp.Curve.JetPencilStage
  tower : MegaEcMrp.Tower.Existence

/-- Top-level stage targets from `ClosureExportRadcomMegaC04C06`. -/
structure MegaC04C06Bundle : Prop where
  sat : SatTheory
  restrict : RestrictionTheory
  slot : RadcomMegaC04C06.SlotTheory
  construction : RadcomMegaC04C06.Construction
  c06Stage : RadcomMegaC04C06.C06Stage

/-- Top-level stage targets from `ClosureExportRadcomMegaC09C10`. -/
structure MegaC09C10Bundle [EvalTheory] [UPTheory] : Prop where
  sat : RadcomMegaC09C10.Coh.SatTheory
  coord : RadcomMegaC09C10.Coh.CoordTheory
  diag : RadcomMegaC09C10.Coh.Limit.DiagTheory.{0}
  limit0 : RadcomC09C10.LimitTheory.{0}
  limit1 : RadcomC09C10.LimitTheory.{1}
  c09Spine : RadcomMegaC09C10.C09.Spine
  c10Spine : RadcomMegaC09C10.C10.Spine

/-- Top-level stage targets from `ClosureExportRadcomMegaC11C13`. -/
structure MegaC11C13Bundle : Prop where
  c11Stage : RadcomMegaC11C13.C11.Stage
  c12Installer : RadcomMegaC11C13.C12.Installer
  c12Stage : RadcomMegaC11C13.C12.Stage
  c13Stage : RadcomMegaC11C13.C13.Stage

/-- Six pillar targets of `ClosureExportRadcomMegaC14C15` (`C15/StageProof.lean`). -/
structure MegaC14C15PillarBundle : Prop where
  restoration : MegaC14C15.Mix.RestorationThm
  returns : MegaC14C15.Mix.ReturnsThm
  propagation : MegaC14C15.Mix.PropagationThm
  comparison : MegaC14C15.Mix.ComparisonThm
  support : MegaC14C15.Mix.SupportThm
  independence : MegaC14C15.Mix.Independence

/-- Full endpoint/stage targets of `ClosureExportRadcomMegaC14C15`. -/
structure MegaC14C15FullBundle : Prop extends MegaC14C15PillarBundle where
  back : MegaC14C15.Sheet.BackAPI
  affordable : MegaC14C15.Coh.Affordable.API
  horizontal : MegaC14C15.HorizontalAPI
  arithmetic : MegaC14C15.Arithmetic
  axisPatch : MegaC14C15.Endpoint.AxisPatch
  splitting : MegaC14C15.Endpoint.Splitting
  descent : MegaC14C15.Endpoint.Descent
  c15Stage : MegaC14C15.C15.Stage

/-! ## 2. Pipeline Stage Witnesses -/

/-- Witness produced by `Tower.Existence` + `C04.Construction` + `C06.Stage` + `C07.Stage`. -/
structure C04C07Out [EvalTheory] (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ) : Prop where
  exists_world :
    ∃ (T : SeedEcTower.Tower) (_ : T.Laws) (_ : T.Levels) (_ : T.Bridge),
      T.E = ⟨a, b, h⟩ ∧ 0 < k ∧
      ∃ (P : GoodSet) (W : Coh)
        (_ : Coords W) (_ : W.Dense) (_ : W.Trimmed)
        (_ : W.TorComplete) (_ : W.Scaled) (_ : RadcomC06Faithful.Monster W)
        (_ : RRegular W P) (_ : (R W P).Linear KB) (_ : Wide W.Neutral)
        (_ : (neutralSheet W).Length) (_ : (neutralSheet W).Tensor)
        (_ : (neutralSheet W).Linear KB) (_ : (neutralSheet W).Tag)
        (Y : Tests T (neutralSheet W)) (K : ℝ),
        W.Bookable ∧ (∃ D₀, SeedC04.Sep.CatSep D₀ (neutralSheet W)) ∧
        C07InputBridge P Y K ∧ C07Built W P T.E

/-- Mid-spine witness produced by `C09.Spine` + `C08` + `inner` limit + `C10.Spine`. -/
structure C09C10Out [EvalTheory] [UPTheory] (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ) :
    Prop where
  exists_room_and_rig :
    ∃ (W V : Coh) (_ : W.Here) (_ : W.Scaled) (_ : V.Here)
      (_ : W.Linear KB) (_ : V.Linear KB)
      (G : QGroup), G.Full ∧
      ∃ (r : RadcomMegaC09C10.C10.Room W G k),
        r.Good ∧
        ∃ (ι : Type 1) (U : Ultrafilter ι), RadcomC09C10.FreeUl U ∧
        ∃ (D : Coh) (_ : D.Here) (_ : D.Linear KB),
        ∃ (upL : RadcomC09C10.UPBundle U (fun _ : ι => V.G))
          (L : RadcomMegaC09C10.Diag.Joint U V D upL),
          RadcomMegaC09C10.Diag.Shifted L ∧ 0 < k ∧
          ∃ (E : SeedEcTower.Curve), E = ⟨a, b, h⟩

/-- Concrete `C11`-`C13` calibration and mixed-system witness (`MixX.Mix`). -/
structure C11C13Out (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ) : Prop where
  exists_mix :
    ∃ (T : SeedC06.Tower) (_ : T.Laws) (_ : RadcomMegaC11C13.TowerLevels T)
      (_ : RadcomMegaC11C13.TowerBridge T)
      (D : Coh) (_ : RadcomMegaC11C13.CohCoords D)
      (_ : D.TorComplete) (_ : D.Scaled)
      (Ps : GoodSet) (_ : RadcomMegaC11C13.CohRRegular D Ps)
      (_ : RadcomMegaC11C13.HorizontalAPI)
      (M : RadcomMegaC11C13.MixX.Mix T D k),
      RadcomMegaC11C13.MixX.Core M ∧ RadcomMegaC11C13.MixX.Energy M ∧
      RadcomMegaC11C13.MixX.Transfer M ∧ RadcomMegaC11C13.MixX.Copies M ∧
      RadcomMegaC11C13.C13.Translates M Ps ∧
      ∃ E : SeedEcTower.Curve, E = ⟨a, b, h⟩ ∧ 0 < k

/-- Exact input package consumed by `MegaC14C15.C15.Stage.points` (`C15/Stage.lean`). -/
structure C14C15FinalInputs (a b : ℤ) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (k : ℕ) : Prop where
  exists_final :
    ∃ (T : SeedEcTower.Tower) (_ : T.Laws) (_ : T.Levels) (_ : T.Bridge),
      T.E = ⟨a, b, h⟩ ∧
      ∃ (W : Coh) (_ : MegaC14C15.Coh.Coords W) (_ : W.TorComplete) (_ : W.Scaled)
        (Ps : GoodSet) (_ : MegaC14C15.Coh.RRegular W Ps)
        (gs : MegaC14C15.GaugeSpec T.E) (hd : MegaC14C15.HorizontalData W T.E)
        (bm : MegaC14C15.BaseMultSpec T) (M : MegaC14C15.Mix T W k)
        (_ : MegaC14C15.Mix.Core M gs hd bm) (_ : MegaC14C15.Mix.Energy M)
        (_ : MegaC14C15.Mix.Transfer M gs) (_ : MegaC14C15.Mix.Translates gs M Ps),
        MegaC14C15.C15.Final T W Ps k

/-! ## 3. Minimal Explicit Cross-Mega Adapters (Documented in `BRIDGE_GAPS.md`) -/

/-- Gap G1: isolated `MegaEcMrp.Tower.Existence` to `SeedEcTower.Tower.Existence`. -/
structure EcMrpToSeedEcAdapter : Prop where
  toSeedEc : MegaEcMrp.Tower.Existence → SeedEcTower.Tower.Existence

/-- Gap G3a: `C04C06` + `C07` world witness into `C09.Spine` and `C10.Spine` inputs. -/
structure C04C06ToC09C10Adapter [EvalTheory] [UPTheory] : Prop where
  toC09C10 :
    ∀ {a b : ℤ} {h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0} {k : ℕ},
      HasOrder a b k → C07C08LowerSupply → C08SpineBundle →
      MegaC09C10Bundle → C04C07Out a b h k → C09C10Out a b h k

/-- Gap G3b: `C09C10` witness + `C08Spine` + `C07C08` into `C11`-`C13` `MixX.Mix` witness. -/
structure C09C10ToC11C13Adapter [EvalTheory] [UPTheory] : Prop where
  toC11C13 :
    ∀ {a b : ℤ} {h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0} {k : ℕ},
      C07C08LowerSupply → C08SpineBundle → MegaC11C13Bundle →
      C09C10Out a b h k → C11C13Out a b h k

/-- Gap G3c: `C11C13` (`MixX.Mix`, `SeedC06.Tower`) into `MegaC14C15.C15.Final` inputs. -/
structure C11C13ToC14C15Adapter : Prop where
  toC14C15 :
    ∀ {a b : ℤ} {h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0} {k : ℕ},
      MegaC14C15.HorizontalAPI → MegaC14C15.Arithmetic →
      C11C13Out a b h k → C14C15FinalInputs a b h k

/-- Gap G4: `SeedEcTower.Curve.Point ℚ` transport to `(weier a b).toAffine.Point`. -/
structure ShortCurvePointAdapter : Prop where
  map_indep :
    ∀ {a b : ℤ} {h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0} {k : ℕ},
      (E : SeedEcTower.Curve) → E = ⟨a, b, h⟩ →
      (∃ P : Fin k → E.Point ℚ, ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) →
      ∃ P : Fin k → (weier a b).toAffine.Point,
        ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0

/-- Gap G3d: `C03V2` omits `Rack.instLinear`, leaving `(R W P).Linear KB` explicit in `C06Stage`. -/
structure C06LinearRAdapter : Prop where
  linearR : ∀ (W : Coh) (P : GoodSet) [Coords W] [RRegular W P],
    Nonempty ((R W P).Linear KB)

/-- All cross-Mega interface adapters bundled cleanly for top-level spine tasks. -/
structure CrossMegaLowerAdapters [EvalTheory] [UPTheory] : Prop where
  ecMrp : EcMrpToSeedEcAdapter
  c06LinearR : C06LinearRAdapter
  c04ToC09 : C04C06ToC09C10Adapter
  c09ToC11 : C09C10ToC11C13Adapter
  c11ToC14 : C11C13ToC14C15Adapter
  curvePoint : ShortCurvePointAdapter

/-- Upstream `C04`-`C10` outputs feeding Task 5 (`EcMrp` + `C11`-`C13` + `C14`-`C15`). -/
structure C04C10StageInputs [EvalTheory] [UPTheory] : Prop where
  build : ∀ {a b : ℤ} {h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0} {k : ℕ},
    0 < k → HasOrder a b k → SeedEcTower.Tower.Existence → C09C10Out a b h k

end Conjectures.Bsd.BridgeLowerMega
