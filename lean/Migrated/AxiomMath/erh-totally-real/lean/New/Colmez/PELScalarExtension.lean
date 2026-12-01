import New.Colmez.CMTypeLattice
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Real scalar extension of the bottom CM field in a prescribed CM type -/

noncomputable section
open New NumberField TensorProduct
open scoped Classical nonZeroDivisors
namespace ERH.Colmez

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
variable (P : Parameters k) (Φ : P.BottomCMType)

/-- The evaluation isomorphism for the actual CM readings, extending the
diagonal embedding of the CM field to its real tensor product. -/
def typeScalarExtension : ℝ ⊗[ℚ] P.F ≃ₐ[ℝ] (Φ.val → ℂ) := by
  let f := (typeEmbedding P Φ).toRatAlgHom
  let g := AlgHom.liftEquiv ℚ ℝ P.F (Φ.val → ℂ) f
  have full := typeIdealLattice_full P Φ 1 one_ne_zero
  let L := typeIdealLattice P Φ 1
  have hL : Submodule.span ℝ (L : Set (Φ.val → ℂ)) = ⊤ := IsZLattice.span_top
  have onto : Function.Surjective g := by
    apply (LinearMap.range_eq_top (f := g.toLinearMap)).mp
    rw [← top_le_iff,← hL,Submodule.span_le]
    intro y hy
    obtain ⟨x,_,rfl⟩ := hy
    exact ⟨1 ⊗ₜ[ℚ] x,one_smul ℝ _⟩
  have dim : Module.finrank ℝ (ℝ ⊗[ℚ] P.F) = Module.finrank ℝ (Φ.val → ℂ) := by
    rw [Module.finrank_baseChange,Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,P.card_bottomCMType_val,
      ← Module.finrank_mul_finrank ℚ k P.F,P.finrank_k_F]
  exact AlgEquiv.ofBijective g ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩

@[simp] theorem typeScalarExtension_tmul (r : ℝ) (x : P.F) (i : ↥Φ.val) :
    typeScalarExtension P Φ (r ⊗ₜ[ℚ] x) i = (r : ℂ)*i.val x := rfl

end ERH.Colmez
