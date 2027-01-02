import Conjectures.LanglandsBridges.Assembly.LiuV4.RepHecke
import Conjectures.LanglandsBridges.V4RestrictedQuotientSphericalSchur
namespace LiuGlobalTransfer.Form.Automorphic
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
variable {A : Type} [Group A] [TopologicalSpace A] {rat : A → Prop}
  {f : A → ℂ} {N : Submodule ℂ (A → ℂ)}

def centerSpace (h : Automorphic rat f N) : Submodule ℂ h.Space :=
  Submodule.span ℂ (Set.range fun a : Subgroup.center A => h.rep a.val h.vec)

theorem centerFinite (h : Automorphic rat f N) : FiniteDimensional ℂ h.centerSpace := by
  let J : Subgroup A :=
    { carrier := {g | rightReg A g f = f}
      one_mem' := by change rightReg A 1 f = f; rw [map_one]; rfl
      mul_mem' := by
        intro a b ha hb
        change rightReg A (a*b) f = f
        rw [map_mul,mul_apply_eq_comp,hb,ha]
      inv_mem' := by
        intro a ha
        change rightReg A a⁻¹ f = f
        calc rightReg A a⁻¹ f = rightReg A a⁻¹ (rightReg A a f) := by rw [ha]
          _ = f := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl }
  have sm : IsLocallyConstant (fun a => rightReg A a f) := (h.2.2.2.2.1 f (cyclic_self f)).1
  have ho : IsOpen (J : Set A) := (IsLocallyConstant.iff_isOpen_fiber.mp sm) f
  obtain ⟨Y,fd,adm⟩ := h.2.2.2.2.2 J ho
  let _ : FiniteDimensional ℂ Y := fd
  have sub : h.centerSpace ≤ (Y.map N.mkQ).comap h.orbit.toSubmodule.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    refine ⟨rightReg A a.val f,adm _ (cyclic_shift _ (cyclic_self f)) ?_,rfl⟩
    intro j hj
    change rightReg A j (rightReg A a.val f) = rightReg A a.val f
    rw [← mul_apply_eq_comp,← map_mul,Subgroup.mem_center_iff.mp a.property j,
      map_mul,mul_apply_eq_comp,hj]
  let i := h.orbit.toSubmodule.subtype.comp h.centerSpace.subtype
  exact FiniteDimensional.of_injective (i.codRestrict (Y.map N.mkQ) (fun x => sub x.property))
    (by
      intro x y e
      have z := congrArg (fun z : ↥(Y.map N.mkQ) => z.val) e
      exact Subtype.ext (Subtype.ext z))

theorem centralEigen (h : Automorphic rat f N) :
    ∃ x : h.Space, x ≠ 0 ∧ ∃ χ : Subgroup.center A → ℂ,
      ∀ a : Subgroup.center A, h.rep a.val x = χ a • x := by
  let π := h.rep.comp (Subgroup.center A).subtype
  obtain ⟨x,nx,_,χ,eq⟩ := _root_.commonEigen _ _ π ⊥ (fun a => {a}) h.vec
    h.centerSpace h.centerFinite h.nonzero (by simp) (fun _ hy _ => hy) (by
      intro z _ a b
      simp only [Finset.sum_singleton]
      constructor
      · simp
      · rw [← mul_apply_eq_comp,← map_mul,show a*b=b*a from Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val),map_mul,mul_apply_eq_comp])
  exact ⟨x,nx,χ,fun a => by have ea := eq a; rw [Finset.sum_singleton] at ea; exact ea⟩
#print axioms centerFinite
#print axioms centralEigen
end
end LiuGlobalTransfer.Form.Automorphic
