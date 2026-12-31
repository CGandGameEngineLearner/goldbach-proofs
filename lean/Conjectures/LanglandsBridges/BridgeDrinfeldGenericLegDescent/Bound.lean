import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.BoundNorm
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.BoundRank

namespace GD
variable {K M : Type} [Field K] [Field M] [Algebra K M]

def weightSpace (K : Type) [Field K] [Algebra K M] (t a : M) : Submodule K M  := {
  carrier := {x | IsIntegral (Algebra.adjoin K {t}) x ∧
    IsIntegral (Algebra.adjoin K {t⁻¹}) (a*x)},
  zero_mem' := ⟨isIntegral_zero,by rw [mul_zero]; exact isIntegral_zero⟩, add_mem' := by
    rintro x y ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    exact ⟨h₁.add h₃, by rw [mul_add]; exact h₂.add h₄⟩,
  smul_mem' := by
    rintro c x ⟨h₁,h₂⟩
    change IsIntegral (Algebra.adjoin K {t}) (c • x) ∧ IsIntegral (Algebra.adjoin K {t⁻¹}) (a * (c • x))
    rw [Algebra.smul_def,mul_left_comm]
    exact ⟨(int_mem _ (Subalgebra.algebraMap_mem _ c)).mul h₁,
      (int_mem _ (Subalgebra.algebraMap_mem _ c)).mul h₂⟩
  }

set_option maxHeartbeats 400000 in
theorem finite_step (t a : M) (ht : t ≠ 0)
    [FiniteDimensional (IntermediateField.adjoin K {t⁻¹}) M]
    (h : FiniteDimensional K (weightSpace K t (t*a))) :
    FiniteDimensional K (weightSpace K t a) := by
  classical
  let U := weightSpace K t (t*a)
  let V := weightSpace K t a
  have hle : U ≤ V := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have hint := int_mem (Algebra.adjoin K ({t⁻¹} : Set M)) (Algebra.self_mem_adjoin_singleton K t⁻¹)
    have e : t⁻¹ * (t*a*x) = a*x := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht,one_mul]
    exact e ▸ hint.mul hx.2
  obtain ⟨P,hP⟩ := U.exists_isCompl
  haveI : FiniteDimensional K (P ⊓ V : Submodule K M) := by
    refine grade_finite t⁻¹ a (inv_ne_zero ht) _ (fun x hx => hx.2.2) ?_
    intro x hx hx'
    rw [inv_inv] at hx'
    exact Submodule.disjoint_def.mp hP.disjoint x ⟨hx.2.1,hx'⟩ hx.1
  have eq : U ⊔ P ⊓ V = V := by
    rw [← sup_inf_assoc_of_le P hle, hP.sup_eq_top, top_inf_eq]
  change FiniteDimensional K V
  rw [← eq]
  letI : FiniteDimensional K U := h
  infer_instance

theorem bound (t : M) (ht : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K {t}) M] (d : ℕ) :
    FiniteDimensional K (Submodule.span K {z : M |
      IsIntegral (Algebra.adjoin K {t}) z ∧
      IsIntegral (Algebra.adjoin K {t⁻¹}) ((t⁻¹)^d*z)}) := by
  haveI : FiniteDimensional (IntermediateField.adjoin K {t⁻¹}) M := by
    rw [invField K t]
    infer_instance
  change FiniteDimensional K (Submodule.span K ((weightSpace K t ((t⁻¹)^d)) : Set M))
  rw [Submodule.span_eq]
  induction d with
  | zero =>
    apply finite_step _ _ ht.ne_zero
    rw [pow_zero,mul_one]
    have h : weightSpace K t t = ⊥ := by
      apply le_bot_iff.mp
      intro z hz
      rw [Submodule.mem_bot]
      exact noPole t ht z hz.1 hz.2
    rw [h]
    infer_instance
  | succ d ih =>
    apply finite_step _ _ ht.ne_zero
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ht.ne_zero,one_mul]
    exact ih

end GD
