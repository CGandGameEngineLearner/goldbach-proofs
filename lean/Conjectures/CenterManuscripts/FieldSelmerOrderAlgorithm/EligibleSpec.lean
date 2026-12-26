import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.CountSpec

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness PRank.Build NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable


abbrev Data := Input × ℕ × Cert

def EligibleSpec : Prop :=
  ∃ ok : Data × Code.Word × Bool → Prop, REPred ok ∧
  ∀ {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K} [E.IsElliptic]
    {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H] [Normal ℚ H]
    {a : K} {x : Input} {m : ℕ} {t : Cert} {w : Code.Word} {β : H} {c : Cand E H (4*m)},
  valid a x.1 →
  E = elliptic a x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 →
  2 ≤ m → SplitData E (4*m) M H → IsIntegral ℤ β →
  val β t.a0 = algebraMap K H a →
  Code.Setup β E (4*m) (translate t.h t.a0 x) (Code.autos t) t.points →
  Code.read β (translate t.h t.a0 x) (Code.autos t) w c →
  ∀ b : Bool, ok ((x,m,t),w,b) ↔ (b = true ↔ Count.Eligible E m c)

end
end SelOrder
