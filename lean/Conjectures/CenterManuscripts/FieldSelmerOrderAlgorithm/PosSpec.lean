import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.TagsSpec

namespace SelOrder.Pos
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness PRank.Build NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable


def PosSpec : Prop :=
  ∃ ok : Input × ℕ × Cert × Code.Word → Prop, REPred ok ∧
  ∀ {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K} [E.IsElliptic]
    {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
    {a : K} {x : Input} {m : ℕ} {t : Cert} {w : Code.Word} {β : H} {c : Cand E H (4*m)},
  valid a x.1 →
  E = elliptic a x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 →
  2 ≤ m → SplitData E (4*m) M H → IsIntegral ℤ β →
  val β t.a0 = algebraMap K H a →
  Code.Setup β E (4*m) (translate t.h t.a0 x) (Code.autos t) t.points →
  Code.read β (translate t.h t.a0 x) (Code.autos t) w c →
  coc E c → (∀ σ, m • (c σ).val = 0) →
  (ok (x,m,t,w) ↔ ∀ v : Place K, localSolution E (rise E c) (v.adicCompletion K))

end
end SelOrder.Pos
