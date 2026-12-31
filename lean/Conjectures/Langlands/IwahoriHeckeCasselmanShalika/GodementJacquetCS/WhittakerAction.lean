
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerHecke
import Mathlib.GroupTheory.GroupAction.Quotient


/-!
# Stability of the spherical Whittaker space under Hecke convolution

Left K translates permute the finite quotient of a double coset by K.
The change of representative on the right disappears by K-invariance.
-/

noncomputable section
open Finset Matrix

namespace LanglandsAutomorphic.GodementJacquetCS.Whittaker

variable {F : Type*} [Field F] {n q : ℕ} {O : Subring F} {π : F}

variable {ψ : F → ℂ} {W : GroupOf n F → ℂ}

theorem scalar_spherical (hW : Spherical O ψ W) (c : ℂ) :
    Spherical O ψ (fun g => c * W g) := by
  constructor
  · intro g k hk
    rw [hW.right _ _ hk]
  · intro u g hu
    rw [hW.left _ _ hu, mul_left_comm]

def permuteFiber {k : GroupOf n F} (hk : k ∈ compact O n) (t : GroupOf n F)
    (x : Fiber O t) : Fiber O t :=
  ⟨k • x.val, by
    obtain ⟨g, ⟨a,ha,b,hb,he⟩, h⟩ := x.property
    refine ⟨k * g, ⟨k * a, (compact O n).mul_mem hk ha, b, hb, ?_⟩, ?_⟩
    · rw [he, mul_assoc, mul_assoc, mul_assoc]
    · rw [← h]
      rfl⟩

theorem coset_value (hW : Spherical O ψ W) (g : GroupOf n F)
    {a b : GroupOf n F} (he : (QuotientGroup.mk a : GroupOf n F ⧸ compact O n) =
      QuotientGroup.mk b) : W (g * a) = W (g * b) := by
  have h := hW.right (g * a) _ (QuotientGroup.eq.mp he)
  simpa only [mul_assoc, mul_inv_cancel_left] using h.symm

theorem operator_spherical (hW : Spherical O ψ W) {t : GroupOf n F}
    (hf : Fintype (Fiber O t)) : Spherical O ψ (operator O t W) := by
  constructor
  · intro g k hk
    rw [operator, operator, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have hi : Function.Injective (permuteFiber hk t) := by
      intro a b he
      exact Subtype.ext (MulAction.injective k (congrArg Subtype.val he))
    apply Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hi)
    intro x
    rw [mul_assoc]
    apply coset_value hW
    rw [QuotientGroup.out_eq']
    change k • (QuotientGroup.mk x.val.out : GroupOf n F ⧸ compact O n) = k • x.val
    rw [QuotientGroup.out_eq']
  · intro u g hu
    rw [operator, operator, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_assoc, hW.left _ _ hu]

end LanglandsAutomorphic.GodementJacquetCS.Whittaker
