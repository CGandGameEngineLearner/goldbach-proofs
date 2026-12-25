import Conjectures.Bsd.ClosureShaAvMxBaseV1.M01MxCoreAndPaths

/-!
Pure signature-only `[NNTheory]`-qualified V2 restatements (`p383`) of the
evaluation and word right-inverse kits of `SAV.MX`.

Each target carries exactly the instance context of the upstream proof
(the `p281` blocks `BlockM2EvalKit` / `BlockM3WordKits` only assumed `[NNData]`):
- `EvalKitV2`      : OAI `MX/Eval/Proof`
  (`evalKit [NNData] [NNTheory] [MetricKit] [PathKit] : EvalKit`)
- `WordKitV2`      : OAI `MX/RI/WordProof`
  (`wordKit [NNData] [SmoothKit] [PathKit] [NNTheory] [MetricKit] : WordKit`)
- `WordLocalKitV2` : OAI `MX/RI/WordLocalProof`
  (`wordLocalKit [NNData] [MetricKit] [NNTheory] [DiscKit] : WordLocalKit`)

Reuses verbatim merged `EvalKit`, `WordKit`, `WordLocalKit`, `PathKit`
(`ClosureShaAvMxBaseV1`), `NNData`, `NNTheory`, `SmoothKit`, `DiscKit`
(`ClosureShaAvApproxBaseV1`) and `SAV.MetricKit` (`ClosureShaAvCoarseV1`).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1 Conjectures.Bsd.ShaAvMxBaseV1

/-- Public task 1 (OAI `MX/Eval/Proof`, `evalKit`): uniform atom coefficient
bounds and Gauss bounds on packets and axis paths, under `[NNData] [NNTheory]`
plus the merged background kits `[SAV.MetricKit] [PathKit]`. -/
def EvalKitV2 : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [PathKit] → EvalKit

/-- Public task 2 (OAI `MX/RI/WordProof`, `wordKit`): short right inverse for
origin word evaluation with finite exceptional primes and linear cost, under
`[NNData] [NNTheory] [SAV.MetricKit] [SmoothKit] [PathKit]`. -/
def WordKitV2 : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [SmoothKit] → [PathKit] → WordKit

/-- Public task 3 (OAI `MX/RI/WordLocalProof`, `wordLocalKit`): integral
translated word evaluations with local integral right inverses at all but finitely
many primes, under `[NNData] [NNTheory] [SAV.MetricKit] [DiscKit]`. -/
def WordLocalKitV2 : Prop :=
  [NNData] → [NNTheory] → [SAV.MetricKit] → [DiscKit] → WordLocalKit

end Conjectures.Bsd.ShaAvMxV2
