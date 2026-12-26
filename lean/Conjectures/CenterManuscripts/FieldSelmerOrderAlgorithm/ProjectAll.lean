import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Descent
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Equi
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Back
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.FamilyLaw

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
open Adic Geo
variable {r : ℕ} {F : Type} [Field F] [NumberField F]

def frozen (H : IntermediateField K (L K)) [Normal K H] (E : WeierstrassCurve K)
    (P : S J D → Pts E J) :=
  ∀ (σ : G K), res H σ = 1 → ∀ w, Witness.Action E (res J σ) (P w) = P (push (res J σ) w)

lemma project_all (h : H ≤ J) (P : S J (modulus r) → Pts E J)
    (hp : frozen H E P) {R : H → Prop}
    (cover : ∀ x : H, IsIntegral ℤ x → ∃ y, R y ∧ Close (modulus r:H) y x) :
    ∃ A : Rows H, InBox R A ∧ ∀ w : S J (modulus r), ∃ B : Rows J,
      beside w.val r (move (IntermediateField.inclusion h) A) B ∧ system (E.baseChange J) (P w) B := by
  let f := IntermediateField.inclusion h
  obtain ⟨B,hB,hB'⟩ := matrix K (fun w => row (P w)) (fun w => pnz (ns _))
  have he (σ : G K) (he : res H σ = 1) (w) (i j) :
      res J σ (B w i j) = B (push (res J σ) w) i j := by
    apply hB'
    rw [← hp σ he,Witness.Action,row_embed]
    rfl
  choose A hi ha using fun i j => descent h (mod_pos r).ne' (fun w => B w i j)
    (fun w => (hB w).1 i j) (fun σ e w => he σ e w i j)
  choose U hu hc using fun i j => cover _ (hi i j)
  refine ⟨U,hu,fun w => ⟨B w,fun i j => ?_,hB w⟩⟩
  have hh := hc i j
  have t := (im_integral f.toRingHom _).mpr hh
  rw [map_div₀,map_sub,map_natCast] at t
  have hU := (diff_int hh).add (hi i j)
  rw [sub_add_cancel] at hU
  refine ⟨((im_integral f.toRingHom _).mpr hU).sub ((hB w).1 i j),?_⟩
  change w.val.valuation J ((f (U i j) - B w i j) / (modulus r:J)) ≤ 1
  rw [← sub_add_sub_cancel _ (f (A i j)),add_div]
  exact ((w.val.valuation J).map_add _ _).trans (max_le (bounded _ t) (ha i j w))

lemma frozen_of_law (h : H ≤ J) {c : Cand E H q} (hc : coc E c) {P : S J D → Pts E J}
    (hp : Law E c P) : frozen H E P := by
  intro σ e w
  have h1 : (c 1).val = 0 := by
    have t := hc 1 1
    rw [one_mul] at t
    have he : ∀ T : Pts E H, Witness.Action E (1 : GalH K H) T = T := by intro T;cases T <;> rfl
    rw [he] at t
    exact add_left_cancel (show (c 1).val + (c 1).val = (c 1).val + 0 by rw [← t,add_zero])
  rw [law_eq h hp,e,h1,map_zero,add_zero]

lemma frozen_shift (h : H ≤ J) {P : S J D → Pts E J} (hp : frozen H E P) (t : Pts E H) :
    frozen H E (fun w => P w + embed E (IntermediateField.inclusion h) t) := by
  intro σ e w
  rw [map_add,hp σ e,action_inc,e]
  have he : Witness.Action E (1 : GalH K H) t = t := by cases t <;> rfl
  rw [he]
end Places

end
end SelOrder
