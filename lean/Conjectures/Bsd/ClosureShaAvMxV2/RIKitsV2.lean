import Conjectures.Bsd.ClosureShaAvMxBaseV1.M01MxCoreAndPaths

/-!
Pure signature-only `[NNTheory]`-qualified V2 restatements (`p383`) of the
torsion-grid and global right-inverse kits of `SAV.MX`.

Each target carries exactly the instance context of the upstream proof
(the `p281` blocks `BlockM4GridRIKit` / `BlockM5RIKit` omitted `[NNTheory]`):
- `GridRIKitV2` : OAI `MX/GridRI/Proof` (`gridRIKit [NNData] [NNTheory] [TorusKit]
  [MetricKit] [PathKit] [EvalKit] [WordKit] [WordLocalKit] : GridRIKit`)
- `RIKitV2`     : OAI `MX/RI/Proof` (`riKit [NNData] [GridRIKit] [EvalKit] [PathKit]
  [NNTheory] [MetricKit] : RIKit`)

Reuses verbatim merged `GridRIKit`, `RIKit`, `EvalKit`, `WordKit`, `WordLocalKit`,
`PathKit` (`ClosureShaAvMxBaseV1`), `NNData`, `NNTheory` (`ClosureShaAvApproxBaseV1`)
and `SAV.MetricKit`, `SAV.TorusKit` (`ClosureShaAvCoarseV1`).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1 Conjectures.Bsd.ShaAvMxBaseV1

/-- Public task 4 (OAI `MX/GridRI/Proof`, `gridRIKit`): short right inverse at the
origin plus local integral right inverses on rational `2 ^ l`-torsion grids, under
`[NNData] [NNTheory] [SAV.TorusKit] [SAV.MetricKit] [PathKit]` and the kit inputs
`[EvalKit] [WordKit] [WordLocalKit]`. -/
def GridRIKitV2 : Prop :=
  [NNData] → [NNTheory] → [SAV.TorusKit] → [SAV.MetricKit] → [PathKit] →
  [EvalKit] → [WordKit] → [WordLocalKit] → GridRIKit

/-- Public task 5 (OAI `MX/RI/Proof`, `riKit`): global short right inverse whose
products with every translated evaluation have unit determinant at the required
primes, under `[NNData] [NNTheory] [SAV.MetricKit] [PathKit]` and the kit inputs
`[EvalKit] [GridRIKit]`. -/
def RIKitV2 : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [PathKit] →
  [EvalKit] → [GridRIKit] → RIKit

end Conjectures.Bsd.ShaAvMxV2
