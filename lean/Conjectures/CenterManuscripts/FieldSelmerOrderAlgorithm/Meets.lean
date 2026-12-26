import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.ProjectAll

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

variable {c : Cand E H q}
lemma check_frame {A : Rows H} (h : H ≤ J) {P : S J (modulus r) → Pts E J}
    (ha : ∀ w : S J (modulus r), ∃ B : Rows J,
      beside w.val r (move (IntermediateField.inclusion h) A) B ∧ system (E.baseChange J) (P w) B) :
    Frame (probe r) (E.baseChange H) A := by
  apply back_frame (IntermediateField.inclusion h).toRingHom
  rw [map_base]
  apply near_frame
  intro w
  obtain ⟨B,hb,pb⟩ := ha w
  exact ⟨B,hb,frame_of_system _ pb⟩

lemma meets [E.IsElliptic] (hc : coc E c)
    (hf : ∀ v : Place K, localSolution E (rise E c) (v.adicCompletion K))
    {R : H → Prop}
    (cover : ∀ x : H, IsIntegral ℤ x → ∃ y, R y ∧ Close (modulus r:H) y x) :
    trial E c r R := by
  obtain ⟨J,_,_,_,h,P,hp⟩ := family hc (mod_pos r).ne' hf
  let f := IntermediateField.inclusion h
  have hp' := frozen_of_law h hc (P:=P) hp
  obtain ⟨A,ha,hA⟩ := project_all h P hp' cover
  refine ⟨A,ha,check_frame h (P:=P) hA,fun ρ t => ?_⟩
  let T := embed E f t.val
  let Q := fun w => P w + T
  obtain ⟨Z,hz,hZ⟩ := project_all h Q (frozen_shift h hp' t.val) cover
  refine ⟨Z,hz,check_frame h (P:=Q) hZ,?_,?_⟩
  · apply back_bridge f.toRingHom
    rw [map_base]
    change Bridge _ _ _ (f ∘ row t.val) _
    rw [← row_embed]
    apply near_bridge
    intro w
    obtain ⟨B,hb,pb⟩ := hA w
    obtain ⟨U,hu,pu⟩ := hZ w
    exact ⟨B,U,hb,hu,bridge_of_sum _ pb.2.2 pu.2.2 rfl⟩
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F:=K) (K₁:=H) (L K) ρ
  change res H σ = ρ at hσ
  subst ρ
  let γ := res J σ
  apply back_bridge f.toRingHom
  rw [map_base]
  change Bridge _ _ _ (f ∘ row _) _
  rw [← row_embed]
  apply near_bridge
  intro w
  let u := push γ⁻¹ w
  have e : push γ u = w := by unfold u;rw [← push_mul,mul_inv_cancel,push_one]
  obtain ⟨B,hb,pb⟩ := hA u
  obtain ⟨U,hu,pu⟩ := hZ w
  refine ⟨U,move γ B,hu,?_,bridge_of_sum _ (Q:=Witness.Action E γ (P u)) pu.2.2 ?_ ?_⟩
  · intro i j
    have hh := like.move (w:=u) (hb i j) γ
    rw [e] at hh
    change like _ _ (γ (f (A i j))) _ at hh
    rw [show γ (f (A i j)) = f (res H σ (A i j)) from inc_move h σ _] at hh
    exact hh
  · intro i
    obtain ⟨x,hx⟩ := pb.2.2 i
    refine ⟨γ x,?_⟩
    rw [Witness.Action,row_embed]
    funext j;simp [move,hx]
  have t' := law_eq (c:=c) (P:=P) h hp σ u
  rw [show push (res J σ) u = w from e] at t'
  rw [t',map_sub]
  change P w + embed E f _ = P w + T + (embed E f _ - T)
  abel
end Places

end
end SelOrder
