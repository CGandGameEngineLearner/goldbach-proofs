import Conjectures.Bsd.ClosureShaAvMxV2.EvalWordKitsV2
import Conjectures.Bsd.ClosureShaAvMxV2.RIKitsV2
import Conjectures.Bsd.ClosureShaAvMxBaseV1.M02JetsRawAndDraw

/-!
Pure signature-only `[NNTheory]`-qualified V2 restatements (`p383`) of the
`SAV.MX` assembly kits, plus the V2 glue into `ShaAvArenaV2.BlockMxTheory`.

Each target carries exactly the instance context of the upstream proofs
(the `p281` blocks `BlockM6WalkBridgeLoc` / `BlockM7RealizeCosts` omitted
`[MetricKit]`, `[ShiftLaw]`, `[SmoothKit]`, `[DiscKit]`, `[EvalKit]`):
- `WalkBridgeLocV2` : OAI `MX/Path/WalkProof` (`walkKit`, section `[ShiftLaw]`),
  `MX/Bridge/Proof` (`bridgeKit`), `MX/Loc/Kit` (`localizationKit`, section `[EvalKit]`)
- `RealizeCostsV2`  : OAI `MX/Assembly/{Realize,Costs,Combine}`
  (`realize`, `costs`, `transfers`)
- `GlueToMxTheoryV2`: the seven V2 blocks above and `BuildMatrixKitV` close
  `Conjectures.Bsd.ShaAvArenaV2.BlockMxTheory` (OAI `MX/Assembly/Combine`, `ofTransfers`)

Reuses verbatim merged `WalkKit`, `BridgeKit`, `LocalizationKit`, `large`, `Jets.Raw.Theory`,
`BuildMatrixKitV` (`ClosureShaAvMxBaseV1`), `NNData`, `NNTheory`, `SmoothKit`, `DiscKit`
(`ClosureShaAvApproxBaseV1`), `SAV.MetricKit`, `SAV.TorusKit`, `SAV.ArchTorusKit`,
`SAV.ShiftLaw` (`ClosureShaAvCoarseV1`) and `BlockMxTheory` (`ClosureShaAvArenaV2`).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvApproxBaseV1 Conjectures.Bsd.ShaAvMxBaseV1
open Filter

/-- Public task 6 (OAI `MX/Path/WalkProof`, `MX/Bridge/Proof`, `MX/Loc/Kit`):
comparison walks, ramification/meet bridges, and test localization for all draws on
large dynamic data, under the full upstream context including `[NNTheory]`. -/
def WalkBridgeLocV2 : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [SAV.ShiftLaw] → [SAV.ArchTorusKit] →
  [PathKit] → [SmoothKit] → [DiscKit] → [EvalKit] →
    WalkKit ∧ BridgeKit ∧ LocalizationKit

/-- Public task 7 (OAI `MX/Assembly/{Realize,Costs,Combine}`): realize draws from
`RIKit`, bound their solution costs, and assemble `Jets.Raw.Theory A.arena` eventually
along `large X`, under the full upstream context including `[NNTheory]`. -/
def RealizeCostsV2 : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [SAV.ArchTorusKit] → [PathKit] →
  [EvalKit] → [RIKit] → [WalkKit] → [BridgeKit] → [LocalizationKit] →
    ∀ (X : AV) [X.Algebraic] [X.Standard] [NeZero (AV.g X)]
      (F : Amb) [NumberField F], X.Defined F →
      ∀ᶠ A in large X, F ≤ A.K →
        @Jets.Raw.Theory A.u A.K A.num A.gal A.arena

/-- Public glue task 8 (OAI `MX/Assembly/Combine`, `ofTransfers`): the seven V2 blocks
plus the `SF.Jets.Complete` builder `BuildMatrixKitV` close
`Conjectures.Bsd.ShaAvArenaV2.BlockMxTheory` with zero adapter gap. -/
def GlueToMxTheoryV2 : Prop :=
  [SAV.MetricKit] → [SAV.ShiftLaw] → [SAV.TorusKit] → [NNData] → [NNTheory] →
  [PathKit] → [SmoothKit] → [DiscKit] → BuildMatrixKitV →
  EvalKitV2 → WordKitV2 → WordLocalKitV2 → GridRIKitV2 → RIKitV2 →
  WalkBridgeLocV2 → RealizeCostsV2 →
    Conjectures.Bsd.ShaAvArenaV2.BlockMxTheory

end Conjectures.Bsd.ShaAvMxV2
