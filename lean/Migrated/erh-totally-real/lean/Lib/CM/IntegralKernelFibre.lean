import Lib.CM.KernelSpecialization
import Lib.Shimura.AbelianScheme.Pairings
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # The special fibre of a finite CM scalar kernel

After a group base change to a field, the tensor product of the finite kernel
algebra represents the kernel of the same scalar on the new group. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Over
open scoped TensorProduct

namespace New.CMGoodReduction

variable {R k O : Type} [CommRing R] [Field k] [Algebra R k] [Ring O]
  {A : Over (Spec (.of R))} [AddObj A] [ModuleObj O A]
  {A₀ : Over (Spec (.of k))} [AddObj A₀] [ModuleObj O A₀]
  {p : (Over.map (specMap (algebraMap R k))).obj A₀ ⟶ A}

/-- Construct the inclusion of the tensor-product kernel, prove its universal
property and identify its square with the original kernel as a pullback. -/
theorem scalar_kernel_baseChange (hp : IsGroupBaseChange (specMap (algebraMap R k)) p)
    (a : O) {S : CommAlgCat R} {ι : specOver R S ⟶ A}
    (hK : Variety.IsFiniteKernelRing (a • 𝟙 A) S ι) :
    ∃ i₀ : specOver k (k ⊗[R] S) ⟶ A₀,
      Variety.IsFiniteKernelRing (a • 𝟙 A₀) (.of k (k ⊗[R] S)) i₀ ∧
      IsPullback i₀.left (specMap (Algebra.TensorProduct.includeRight : S →ₐ[R] k ⊗[R] S).toRingHom)
        p.left ι.left := by
  let := hK.finite
  let b := specMap (algebraMap R k)
  let T := specOver k (k ⊗[R] S)
  let g := specMap (Algebra.TensorProduct.includeRight : S →ₐ[R] k ⊗[R] S).toRingHom
  have hT : IsPullback T.hom g b (specOver R S).hom :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_tensorProduct R k S)
  let j : (Over.map b).obj T ⟶ specOver R S := homMk g hT.w.symm
  let i₀ : T ⟶ A₀ := hp.pointEquiv.symm (j ≫ ι)
  have hi : hp.pointEquiv i₀ = j ≫ ι := hp.pointEquiv.apply_symm_apply _
  have hsq : i₀.left ≫ p.left = g ≫ ι.left := congrArg CommaMorphism.left hi
  have hrect : IsPullback (i₀.left ≫ A₀.hom) g b (ι.left ≫ A.hom) := by
    rw [Over.w, Over.w]
    exact hT
  have hpb : IsPullback i₀.left g p.left ι.left := hrect.of_right hsq hp.isPullback.flip
  have hzero : i₀ ≫ (a • 𝟙 A₀) = 0 := by
    apply hp.pointEquiv.injective
    have hh : a • ι = 0 := by simpa using hK.comp_eq_zero
    rw [ModuleObj.comp_smul, Category.comp_id, map_smul, hi, ← ModuleObj.comp_smul, hh, comp_zero, map_zero]
  refine ⟨i₀, { finite := inferInstanceAs (Module.Finite k (k ⊗[R] S))
                flat := inferInstanceAs (Module.Flat k (k ⊗[R] S))
                isClosedImmersion := MorphismProperty.of_isPullback hpb.flip hK.isClosedImmersion
                comp_eq_zero := hzero
                exists_comp_eq := ?_ }, hpb⟩
  intro X y hy
  have hz : a • y = 0 := by simpa using hy
  have hz' : hp.pointEquiv y ≫ (a • 𝟙 A) = 0 := by
    simp only [ModuleObj.comp_smul, Category.comp_id, ← map_smul, hz, map_zero]
  obtain ⟨r, hr⟩ := hK.exists_comp_eq (hp.pointEquiv y) hz'
  have hcomm : y.left ≫ p.left = r.left ≫ ι.left := (congrArg CommaMorphism.left hr).symm
  let l := hpb.lift y.left r.left hcomm
  have hl : l ≫ i₀.left = y.left := hpb.lift_fst ..
  exact ⟨homMk l (by rw [← i₀.w, ← Category.assoc, hl, y.w]), OverMorphism.ext hl⟩

end New.CMGoodReduction
