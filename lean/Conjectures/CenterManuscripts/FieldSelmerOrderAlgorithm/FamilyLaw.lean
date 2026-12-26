import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Family

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}

variable {c : Cand E H q}

def Law (E : WeierstrassCurve K) (c : Cand E H q) (P : S J D → Pts E J) :=
  ∀ (σ : G K) w, act E σ (embed E J.val (P w)) =
    embed E J.val (P (push (res J σ) w)) + rise E c σ

lemma inc_move (h : H ≤ J) (σ : G K) (x : H) :
    res J σ (IntermediateField.inclusion h x) = IntermediateField.inclusion h (res H σ x) :=
  Subtype.ext ((AlgEquiv.restrictNormalHom_apply J σ (IntermediateField.inclusion h x)).trans
    (AlgEquiv.restrictNormalHom_apply H σ x).symm)

lemma action_inc (h : H ≤ J) (σ : G K) (T : Pts E H) :
    Witness.Action E (res J σ) (embed E (IntermediateField.inclusion h) T) =
      embed E (IntermediateField.inclusion h) (Witness.Action E (res H σ) T) := by
  have he : (res J σ).toAlgHom.comp (IntermediateField.inclusion h) =
      (IntermediateField.inclusion h).comp (res H σ).toAlgHom := AlgHom.ext (inc_move h σ)
  unfold Witness.Action embed
  rw [Affine.Point.map_map,Affine.Point.map_map,he]

lemma law_eq (h : H ≤ J) {P : S J D → Pts E J} (hp : Law E c P) (σ : G K) (w : S J D) :
    Witness.Action E (res J σ) (P w) = P (push (res J σ) w) +
      embed E (IntermediateField.inclusion h) (c (res H σ)).val := by
  apply Affine.Point.map_injective (W':=E.toAffine) J.val
  have hi := hp σ w
  rw [act_embed,rise] at hi
  unfold embed at hi ⊢
  rw [hi,map_add,Affine.Point.map_map]
  rfl
end Places

end
end SelOrder
