import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Spots

namespace SelOrder.Places
noncomputable section
open scoped Classical Pointwise
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)

def FamilySpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K} [E.IsElliptic]
    {H : IntermediateField K (L K)} [NumberField H] [Normal K H] {q D : ℕ}
    {c : Cand E H q}, coc E c → D ≠ 0 →
    (∀ v : Place K, localSolution E (rise E c) (v.adicCompletion K)) →
    ∃ J : IntermediateField K (L K), ∃ (_ : NumberField J) (_ : Normal K J) (_ : Normal ℚ J),
      H ≤ J ∧ ∃ P : S J D → Pts E J, ∀ (σ : G K) w,
        act E σ (embed E J.val (P w)) =
          embed E J.val (P (push (res J σ) w)) + rise E c σ

end
end SelOrder.Places
