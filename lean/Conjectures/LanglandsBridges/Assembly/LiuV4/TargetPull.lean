import Conjectures.LanglandsBridges.Assembly.LiuV4.FormOrigin
namespace LiuGlobalTransfer.Form
open Filter
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

variable {P : Type} {H : P → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  {J : P → Type} [∀ v, Group (J v)] [∀ v, TopologicalSpace (J v)]

def CosetReps {A : Type} [Group A] (K : Subgroup A) (b : A) (R : Finset A) :=
  (∀ a ∈ R, a ∈ DoubleCoset.doubleCoset b K K) ∧
  ∀ a : A, a ∈ DoubleCoset.doubleCoset b K K → ∃! y : ↥R, y.val⁻¹ * a ∈ K

open scoped Classical in
def Spherical (C : ∀ v, Subgroup (H v)) (v : P) (K : Subgroup (H v))
    (f : Restricted H C → ℂ) (N : Submodule ℂ (Restricted H C → ℂ)) (φ : H v → ℂ) :=
  ∀ b, (∃ R, CosetReps K b R) ∧ ∀ R, CosetReps K b R →
    (∑ y ∈ R, fun x => f (x * RestrictedProduct.mulSingle C v y)) - (∑ y ∈ R, φ y) • f ∈ N

def Vanishes {A : Type} [Group A] (R : A → Prop) (f : A → ℂ) :=
  ∀ x : A, ∃ Y : Finset A, Y.Nonempty ∧ (∀ y∈Y, R y) ∧
    ∀ z, R z → (∑ y∈Y, f (y*z*x))=0

def Invariant (C : ∀ v, Subgroup (H v)) (K : ∀ v, Subgroup (H v))
    (U : Set P) (f : Restricted H C → ℂ) :=
  ∀ a : Restricted H C, (∀ v ∈ U, a v ∈ K v) → (∀ v ∉ U, a v=1) →
    (fun x => f (x*a)) = f

theorem pull (C : ∀ v, Subgroup (H v)) (K : ∀ v, Subgroup (J v))
    (e : ∀ v, H v ≃ₜ* J v) (w : Restricted H C ≃ₜ* Restricted J K)
    (hw : ∀ x v, w x v = e v (x v))
    (r : Restricted H C → Prop) (s : Restricted J K → Prop)
    (hr : ∀ x, r x ↔ s (w x))
    (f : Restricted J K → ℂ) (N : Submodule ℂ (Restricted J K → ℂ))
    (aut : Automorphic s f N) :
    let L := fun v => (K v).comap (e v).toMulEquiv.toMonoidHom
    ∃ (T : (Restricted H C → ℂ) ≃ₗ[ℂ] (Restricted J K → ℂ))
      (g : Restricted H C → ℂ) (M : Submodule ℂ (Restricted H C → ℂ)),
      (∀ y x, T y (w x) = y x) ∧ T g = f ∧ M.map T.toLinearMap = N ∧
      Automorphic r g M ∧ (M = ⊥ ↔ N = ⊥) ∧
      (∀ U, Invariant C L U g ↔ Invariant K K U f) ∧
      (∀ R, Vanishes (R ∘ w) g ↔ Vanishes R f) ∧
      ∀ v φ, Spherical C v (L v) g M (φ ∘ e v) ↔ Spherical K v (K v) f N φ := by
  classical
  intro L
  obtain ⟨T,_,_,single,_,ev,tr,all⟩ := carries _ _ _ C K e w hw
  obtain ⟨g,rfl⟩ := T.surjective f
  let M := N.map T.symm.toLinearMap
  have hn : M.map T.toLinearMap = N := by
    ext y
    simp [M, Submodule.mem_map_equiv]
  have chk := all L K (fun _ _ => Iff.rfl) g M
  dsimp only at chk
  rw [hn] at chk
  obtain ⟨mem,_,bot,van,fix,_,auto,_,_,spec⟩ := chk
  refine ⟨T,g,M,ev,rfl,hn,(auto r s hr).mpr aut,bot,fix,fun R => van _ _ (fun _ => Iff.rfl),?_⟩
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
#print axioms pull
end LiuGlobalTransfer.Form
