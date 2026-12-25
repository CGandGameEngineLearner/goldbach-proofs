import Conjectures.Bsd.ClosurePatchUpperFaithfulV2.PasAndFlatsV2
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2.BridgeV2Reexports
import Conjectures.Bsd.ClosurePatchUpperFaithfulV2.FaithfulBalletAirDown

/-!
Three coarse conditional big-block Target propositions for the faithful WeakBSD
Upper Bound repair pack (minimal task count, coarse-first):
1. RepairedMegaTargetsV2: all five repaired v2 targets (PasCockpitBoardPackV2,
   FlatsStampDeployBarrierV2, HwCoreFoldCoverV2, BalletRunwayV2, ExplicitPsiTheoryV2).
2. BalletAndAirBudgetV2: exfalso-free, proxy-free BalletV2 and Assembly.AirBudget
   delivering SeedTests.Window.CellTests over SeedEc.Env (width = 1/10, no unbounded c).
3. DownFinishAndUpperChainV2: exfalso-free DownFinishV2 over SeedPlace.PlaceAPI
   (Divisor with consistent and realized) and full stitch to Frozen WeakBSD roots.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
No extra declarations of proof or typeclass kind appear in this module.
-/

noncomputable section

namespace Conjectures.Bsd.PatchUpperFaithfulV2.Stitch

open Conjectures.Bsd.PatchUpperFaithfulV2

/-- Coarse block 1/3: all five repaired v2 Mega targets bundled together.
Note: HwCoreFoldCoverV2 already admits an unconditional proof staged separately,
and PasCockpitBoardPackV2Body is stated over full unital associative rings. -/
def RepairedMegaTargetsV2 : Prop :=
  ∀ [Conjectures.Bsd.RcSqVfMega.Pas.BoardAPI],
    V2.PasCockpitBoardPackV2Body ∧
    V2.FlatsStampDeployBarrierV2 ∧
    Aligned.HwCoreFoldCoverV2 ∧
    Aligned.BalletRunwayV2 ∧
    Aligned.ExplicitPsiTheoryV2

/-- Coarse block 2/3: faithful metric/isometry-coherent BalletV2 and exact
Assembly.AirBudget delivering SeedTests.Window.CellTests over SeedEc.Env. -/
def BalletAndAirBudgetV2 : Prop :=
  TrueAir.BalletV2.BalletRunTheoremV2 ∧
  TrueAir.BalletV2.BalletPerformanceOfRunV2 ∧
  TrueAir.Assembly.AirBudgetDeliversCellTestsV2

/-- Full conditional stitch from faithful HwCore/RcSqVf/TrueAir targets directly
to the four exact frozen WeakBSD Upper Bound propositions. -/
def FullFaithfulUpperToRankUpperV2 : Prop :=
  ∀ [Conjectures.Bsd.SeedPlace.PlaceAPI] [Conjectures.Bsd.RcSqVfMega.Pas.BoardAPI],
    Aligned.HwCoreFaithfulTargets →
    Aligned.RcSqVfFaithfulTargets →
    Aligned.ExplicitPsiTheoryV2 →
    Aligned.BalletRunwayV2 →
    TrueAir.BalletV2.BalletRunAndPerformanceV2 →
    TrueAir.Assembly.AirBudgetDeliversCellTestsV2 →
    TrueAir.DownFinishToFrozenHwTestsV2 →
    (Aligned.FrozenHwTestsProvider →
      Conjectures.Bsd.ErUpperMegaA.PNT.Effective →
      Aligned.ExplicitPsiTheoryV2 →
      Aligned.FrozenErStripZeroFree ∧
      Aligned.FrozenErRadialDeficit ∧
      Aligned.FrozenErArithmeticRoot ∧
      Aligned.FrozenRankUpperRational) →
    (Aligned.HwCoreFaithfulTargets → Conjectures.Bsd.ErUpperMegaA.PNT.Effective) →
    (TrueAir.VFProducerV2 → TrueAir.DownActivateV2 →
      Conjectures.Bsd.SeedEc.Existence → Aligned.FrozenHwTestsProvider) →
    TrueAir.VFProducerV2 →
    TrueAir.DownActivateV2 →
    Conjectures.Bsd.SeedEc.Existence →
    Aligned.FrozenErStripZeroFree ∧
    Aligned.FrozenErRadialDeficit ∧
    Aligned.FrozenErArithmeticRoot ∧
    Aligned.FrozenRankUpperRational

/-- Coarse block 3/3: faithful DownFinishV2 over SeedPlace.PlaceAPI plus full
conditional upper-chain assembly to the frozen WeakBSD Upper Bound roots. -/
def DownFinishAndUpperChainV2 : Prop :=
  TrueAir.DownFinishToFrozenHwTestsV2 ∧ FullFaithfulUpperToRankUpperV2

end Conjectures.Bsd.PatchUpperFaithfulV2.Stitch
