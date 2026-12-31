import Conjectures.LanglandsBridges.Assembly.SmoothQuotient
namespace V1Assembly
theorem smallerLevel {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    {Γ : Subgroup A} (J : Subgroup A) (ho : IsOpen (J : Set A)) (hc : IsCompact (J : Set A))
    (f : A → ℂ) (hf : f ∈ smoothQuotient Γ) :
    ∃ L : Subgroup A, L ≤ J ∧ IsOpen (L : Set A) ∧ IsCompact (L : Set A) ∧
      ∀ x ∈ L, rightTranslate A x f = f := by
  let M : Subgroup A := {
    carrier := {a | rightTranslate A a f = f}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      change rightTranslate A (x*y) f = f
      rw [map_mul,mul_apply_eq_comp,show rightTranslate A y f = f from hy]
      exact hx
    inv_mem' := by
      intro x hx
      change rightTranslate A x⁻¹ f = f
      calc
        _ = rightTranslate A x⁻¹ (rightTranslate A x f) :=
          congrArg (rightTranslate A x⁻¹) (show rightTranslate A x f = f from hx).symm
        _ = f := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl }
  have hm : IsOpen (M : Set A) := (IsLocallyConstant.iff_isOpen_fiber.mp hf.2) f
  have hl : IsOpen ((M ⊓ J : Subgroup A) : Set A) := hm.inter ho
  exact ⟨M ⊓ J,inf_le_right,hl,hc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hl)
    (show ((M ⊓ J : Subgroup A) : Set A) ⊆ J from inf_le_right),fun _ h => h.1⟩
#print axioms smallerLevel
end V1Assembly
