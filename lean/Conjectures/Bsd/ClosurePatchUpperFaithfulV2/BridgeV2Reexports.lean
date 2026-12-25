import Conjectures.Bsd.ClosureBridgeUpperMega
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2.PasAndFlatsV2

/-!
Aligned re-exports of the three verified BridgeUpperMega.V2 repairs
(BalletRunwayV2, HwCoreFoldCoverV2 = HeckeWeilFoldedCellCoverV2, ExplicitPsiTheoryV2)
and the five exact frozen official WeakBSD Upper Bound targets, together with
clean non-refuted bundle definitions for HwCoreMega and RcSqVfMega.

Note: HwCoreFoldCoverV2 has an unconditional proof staged outside this export pack.
All four refuted HwCoreMega targets on origin main (FoldCoverProp,
FlatsStampDeployBarrierTarget, GResetAndClockTarget, TPricesAndSysTarget) and the
refuted RcSqVfMega PasCockpitBoardPackTheory are excluded from the clean bundles.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
No extra declarations of proof or typeclass kind appear in this module.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperFaithfulV2.Aligned

open Conjectures.Bsd.PatchUpperFaithfulV2

abbrev PlaneV2 := Conjectures.Bsd.BridgeUpperMega.V2.PlaneV2
abbrev segV2 := Conjectures.Bsd.BridgeUpperMega.V2.segV2
abbrev IsHPV2 := Conjectures.Bsd.BridgeUpperMega.V2.IsHPV2
abbrev DirectionV2 := Conjectures.Bsd.BridgeUpperMega.V2.DirectionV2
abbrev FoldV2 := Conjectures.Bsd.BridgeUpperMega.V2.FoldV2
abbrev HeckeWeilFoldedCellCoverV2 :=
  Conjectures.Bsd.BridgeUpperMega.V2.HeckeWeilFoldedCellCoverV2
abbrev HwCoreFoldCoverV2 :=
  Conjectures.Bsd.BridgeUpperMega.V2.HwCoreFoldCoverV2

abbrev MomentV2 := Conjectures.Bsd.BridgeUpperMega.V2.MomentV2
abbrev ExplicitPsiTheoryV2 := Conjectures.Bsd.BridgeUpperMega.V2.ExplicitPsiTheoryV2

abbrev TickOp := @Conjectures.Bsd.BridgeUpperMega.V2.TickOp
abbrev openingV2 := @Conjectures.Bsd.BridgeUpperMega.V2.openingV2
abbrev endingV2 := @Conjectures.Bsd.BridgeUpperMega.V2.endingV2
abbrev RunV2 := @Conjectures.Bsd.BridgeUpperMega.V2.RunV2
abbrev RunMachineV2 := @Conjectures.Bsd.BridgeUpperMega.V2.RunMachineV2
abbrev BalletRunwayV2 := Conjectures.Bsd.BridgeUpperMega.V2.BalletRunwayV2
abbrev BalletPerformanceOfRunV2 :=
  Conjectures.Bsd.BridgeUpperMega.V2.BalletPerformanceOfRunV2

abbrev FrozenHwTestsProvider := Conjectures.Bsd.BridgeUpperMega.Frozen.HwTestsProvider
abbrev FrozenErRadialDeficit := Conjectures.Bsd.BridgeUpperMega.Frozen.ErRadialDeficit
abbrev FrozenErStripZeroFree := Conjectures.Bsd.BridgeUpperMega.Frozen.ErStripZeroFree
abbrev FrozenErArithmeticRoot := Conjectures.Bsd.BridgeUpperMega.Frozen.ErArithmeticRoot
abbrev FrozenRankUpperRational := Conjectures.Bsd.BridgeUpperMega.Frozen.RankUpperRational

/-- Non-refuted HwCoreMega targets paired with V2 repairs.
Excludes FoldCoverProp, FlatsStampDeployBarrierTarget, GResetAndClockTarget,
and TPricesAndSysTarget, all refuted upstream. -/
def HwCoreFaithfulTargets : Prop :=
  Conjectures.Bsd.HwCoreMega.E1.LogDerivDistProp ∧
  Conjectures.Bsd.HwCoreMega.E1.HadamardStripProp ∧
  Conjectures.Bsd.HwCoreMega.E1.PrimeOneCountProp ∧
  Conjectures.Bsd.HwCoreMega.M.GameForkProp ∧
  Conjectures.Bsd.HwCoreMega.M.ScanTailProp ∧
  Conjectures.Bsd.HwCoreMega.Info.InfoMonoProp ∧
  Conjectures.Bsd.HwCoreMega.Tile.CardIProp ∧
  Conjectures.Bsd.HwCoreMega.WinPhys.DensityStripProp ∧
  Conjectures.Bsd.HwCoreMega.Targets.ArCutAndScoresTarget ∧
  Conjectures.Bsd.HwCoreMega.Targets.ArAngleAndExtendedTarget ∧
  Conjectures.Bsd.HwCoreMega.Targets.EnSysAndIntegralTarget ∧
  Conjectures.Bsd.HwCoreMega.Targets.GGaussianUpgradeTarget ∧
  Conjectures.Bsd.HwCoreMega.Targets.FlatsSpeedAndEucTarget ∧
  Conjectures.Bsd.HwCoreMega.Targets.FlatsFeedbackAndDiagTarget ∧
  Conjectures.Bsd.HwCoreMega.Targets.TWidthScoreVolTarget ∧
  Conjectures.Bsd.HwCoreMega.Targets.PrismForgeAndWireTarget ∧
  HwCoreFoldCoverV2 ∧
  V2.FlatsStampDeployBarrierV2

/-- Non-refuted RcSqVfMega targets paired with V2.PasCockpitBoardPackV2. -/
def RcSqVfFaithfulTargets : Prop :=
  Conjectures.Bsd.RcSqVfMega.Targets.TropLinearMagCertTheory ∧
  Conjectures.Bsd.RcSqVfMega.Targets.GridSpdAdelicTheory ∧
  Conjectures.Bsd.RcSqVfMega.Targets.PasMahlerNewtonTheory ∧
  Conjectures.Bsd.RcSqVfMega.Targets.PasMahlerCompressionTheory ∧
  Conjectures.Bsd.RcSqVfMega.Targets.SqTransferSailToSoundness ∧
  Conjectures.Bsd.RcSqVfMega.Targets.SqBookTightOfSoundness ∧
  Conjectures.Bsd.RcSqVfMega.Targets.SqSweepEulerTheory ∧
  Conjectures.Bsd.RcSqVfMega.Targets.SqRelayRoundtripTheory ∧
  Conjectures.Bsd.RcSqVfMega.Targets.SqSamplingDiceTheory ∧
  Conjectures.Bsd.RcSqVfMega.Targets.SqEndgameTableauToEngine ∧
  Conjectures.Bsd.RcSqVfMega.Targets.SqVfSweepOfSoundnessTight ∧
  Conjectures.Bsd.RcSqVfMega.Targets.VfForgeSleetToProducer ∧
  Conjectures.Bsd.RcSqVfMega.Targets.PasDeltaSpanCloseRecurrenceTheory ∧
  V2.PasCockpitBoardPackV2

end Conjectures.Bsd.PatchUpperFaithfulV2.Aligned
