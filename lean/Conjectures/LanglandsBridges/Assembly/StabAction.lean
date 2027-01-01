import Conjectures.LanglandsBridges.Assembly.ConjugateFiber
namespace V1Assembly.TraceRoute

theorem stabAction {N G : Type} [Group N] [TopologicalSpace N] [Group G]
    (P : Subgroup G) (e : N →* G) (w z : G) (A : N ≃ₜ* N)
    (conj : ∀ x, e x * z = z * e (A x)) (mem : w*z*w⁻¹ ∈ P) :
    ∃ α : ↥(orbitStab P e w) ≃ₜ* ↥(orbitStab P e w),
      ∀ x : ↥(orbitStab P e w), A x.val = (α x).val := by
  let B := orbitStab P e w
  have equiv (x : N) : x ∈ B ↔ A x ∈ B := by
    have eq : (w * e x * w⁻¹) * (w*z*w⁻¹) = (w*z*w⁻¹) * (w * e (A x) * w⁻¹) := by
      calc
        _ = w * (e x * z) * w⁻¹ := by group
        _ = w * (z * e (A x)) * w⁻¹ := by rw [conj]
        _ = _ := by group
    change w * e x * w⁻¹ ∈ P ↔ w * e (A x) * w⁻¹ ∈ P
    rw [← P.mul_mem_cancel_right mem,eq,P.mul_mem_cancel_left mem]
  have back (x : B) : A.symm x.val ∈ B := by
    rw [equiv, A.apply_symm_apply]
    exact x.property
  let α : B ≃ₜ* B := {
    toFun := fun x => ⟨A x.val,(equiv _).mp x.property⟩
    invFun := fun x => ⟨A.symm x.val,back x⟩
    left_inv := fun x => Subtype.ext (A.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (A.apply_symm_apply x.val)
    map_mul' := fun x y => Subtype.ext (map_mul A x.val y.val)
    continuous_toFun := (A.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (A.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨α,fun _ => rfl⟩

#print axioms stabAction
end V1Assembly.TraceRoute
