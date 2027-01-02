import Conjectures.LanglandsBridges.Assembly.LiuV4.RepHecke
namespace LiuGlobalTransfer.Form
open Filter
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

variable {P : Type} {H : P → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  {J : P → Type} [∀ v, Group (J v)] [∀ v, TopologicalSpace (J v)]


def Matching (C : ∀ v, Subgroup (H v)) (K : ∀ v, Subgroup (J v))
    (e : ∀ v, H v ≃ₜ* J v) (w : Restricted H C ≃ₜ* Restricted J K)
    (r : Restricted H C → Prop) (s : Restricted J K → Prop) := by
  classical
  exact
    ∃ T : (Restricted H C → ℂ) ≃ₗ[ℂ] (Restricted J K → ℂ),
    (∀ y x,T y (w x)=y x) ∧
    ∀ (g : Restricted H C → ℂ) (M : Submodule ℂ (Restricted H C → ℂ)),
    let f := T g
    let N := M.map T.toLinearMap
    (Automorphic r g M ↔ Automorphic s f N) ∧
    (Automorphic r g M → RealizedQuotient C r g M ∧ RealizedQuotient K s f N) ∧
    (M = ⊥ ↔ N = ⊥) ∧ (∀ R, Vanishes (R ∘ w) g ↔ Vanishes R f) ∧
    ∀ D : ∀ v, Subgroup (J v),
    let L := fun v => (D v).comap (e v).toMulEquiv.toMonoidHom
    (∀ U, Invariant C L U g ↔ Invariant K D U f) ∧
    ∀ v φ, Spherical C v (L v) g M (φ ∘ e v) ↔ Spherical K v (D v) f N φ

theorem matching (C : ∀ v, Subgroup (H v)) (K : ∀ v, Subgroup (J v))
    (e : ∀ v, H v ≃ₜ* J v) (w : Restricted H C ≃ₜ* Restricted J K)
    (hw : ∀ x v, w x v = e v (x v))
    (r : Restricted H C → Prop) (s : Restricted J K → Prop)
    (hr : ∀ x, r x ↔ s (w x)) : Matching C K e w r s := by
  classical
  obtain ⟨T,_,_,single,_,ev,tr,all⟩ := carries _ _ _ C K e w hw
  refine ⟨T,ev,?_⟩
  intro g M f N
  have base := all (fun v => (K v).comap (e v).toMulEquiv.toMonoidHom) K
    (fun _ _ => Iff.rfl) g M
  obtain ⟨_,_,bot,van,_,_,auto,_⟩ := base
  have equiv : Automorphic r g M ↔ Automorphic s f N := auto r s hr
  refine ⟨equiv,fun h => ⟨realizeQuotient h,realizeQuotient (equiv.mp h)⟩,bot,
    fun R => van _ _ (fun _ => Iff.rfl),?_⟩
  intro D L
  obtain ⟨mem,_,_,_,fix,_,_,_,_,spec⟩ := all L D (fun _ _ => Iff.rfl) g M
  refine ⟨fix,?_⟩
  unfold f N
  intro v φ
  obtain ⟨_,_,rr,_⟩ := spec v
  have sr : Function.Surjective (fun R : Finset (H v) => R.image (e v)) :=
    fun R => ⟨R.image (e v).symm,by simp [Finset.image_image]⟩
  unfold Spherical
  conv_rhs => rw [(e v).surjective.forall]
  refine forall_congr' fun b => and_congr ?_ ?_
  · conv_rhs => rw [sr.exists]
    exact exists_congr (rr b)
  conv_rhs => rw [sr.forall]
  refine forall_congr' fun R => imp_congr (rr b R) ?_
  rw [← mem, map_sub,map_sum,map_smul,Finset.sum_image (e v).injective.injOn,
    Finset.sum_image (e v).injective.injOn]
  simp only [Function.comp_apply,tr,single]
#print axioms matching
end LiuGlobalTransfer.Form
