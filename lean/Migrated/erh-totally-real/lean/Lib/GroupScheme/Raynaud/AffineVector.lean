import Lib.GroupScheme.Raynaud.CharacterComponents
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Lib.Shimura.AbelianScheme.Basic
import Lib.General.Geometry.PointsOfProperSchemes

/-! # The coordinate bialgebra of an affine F-vector scheme

Pull the zero section, addition, and every scalar morphism back to the given
coordinate ring. The group and module laws on points give Raynaud's formulas
(2) and (3) on these same functions.
-/

noncomputable section

namespace New.Raynaud

open CategoryTheory AlgebraicGeometry New specOver Algebra.TensorProduct
open scoped TensorProduct

variable (R C : Type) [CommRing R] [CommRing C] [Algebra R C] [AddObj (specOver R C)]
  {B D : Type} [CommRing B] [Algebra R B] [CommRing D] [Algebra R D]

private def represent (t : specOver R B ⟶ specOver R C) : C →ₐ[R] B :=
  specOver.map_bijective.surjective t |>.choose

omit [AddObj (specOver R C)] in
@[simp] private theorem spec_represent (t : specOver R B ⟶ specOver R C) :
    specOver.map (represent R C t) = t := (specOver.map_bijective.surjective t).choose_spec

private def pointSum (f g : C →ₐ[R] B) : C →ₐ[R] B :=
  represent R C (specOver.map f + specOver.map g)

@[simp] private theorem spec_pointSum (f g : C →ₐ[R] B) :
    specOver.map (pointSum R C f g) = specOver.map f + specOver.map g := spec_represent ..

@[simp] private theorem comp_pointSum (f g : C →ₐ[R] B) (h : B →ₐ[R] D) :
    h.comp (pointSum R C f g) = pointSum R C (h.comp f) (h.comp g) := by
  apply specOver.map_bijective.injective
  simp [← specOver.map_comp, comp_add]

private theorem pointSum_assoc (f g h : C →ₐ[R] B) :
    pointSum R C (pointSum R C f g) h = pointSum R C f (pointSum R C g h) := by
  apply specOver.map_bijective.injective
  simp [add_assoc]

/-- The comultiplication represents the sum of the two projections. -/
def affineComul : C →ₐ[R] C ⊗[R] C := pointSum R C includeLeft includeRight

/-- The counit represents the zero section. -/
def affineCounit : C →ₐ[R] R := represent R C 0

@[simp] theorem spec_affineCounit : specOver.map (affineCounit R C) = 0 := spec_represent ..

/-- Coordinate bialgebra induced by the commutative group scheme structure. -/
@[instance_reducible] def affineBialgebra : Bialgebra R C := by
  apply Bialgebra.ofAlgHom (affineComul R C) (affineCounit R C)
  · simp only [affineComul, comp_pointSum, map_comp_includeLeft, map_comp_includeRight,
      AlgHom.comp_id, pointSum_assoc]
    congr 1
  · simp only [affineComul, comp_pointSum, map_comp_includeLeft, map_comp_includeRight,
      AlgHom.comp_id]
    apply specOver.map_bijective.injective
    simp [affineCounit, ← specOver.map_comp]
    rfl
  · simp only [affineComul, comp_pointSum, map_comp_includeLeft, map_comp_includeRight,
      AlgHom.comp_id]
    apply specOver.map_bijective.injective
    simp [affineCounit, ← specOver.map_comp]
    rfl

/-- Negation on the affine group scheme supplies the antipode. -/
@[instance_reducible] def affineHopfAlgebra : HopfAlgebra R C := by
  letI := affineBialgebra R C
  let neg := represent R C (-𝟙 (specOver R C))
  apply HopfAlgebra.ofAlgHom neg
  · change (productMap neg (AlgHom.id R C)).comp (affineComul R C) =
      (Algebra.ofId R C).comp (affineCounit R C)
    apply specOver.map_bijective.injective
    simp [affineComul, productMap_left, productMap_right, neg, ← specOver.map_comp]
  · change (productMap (AlgHom.id R C) neg).comp (affineComul R C) =
      (Algebra.ofId R C).comp (affineCounit R C)
    apply specOver.map_bijective.injective
    simp [affineComul, productMap_left, productMap_right, neg, ← specOver.map_comp]

/-- Ring-valued group-scheme points correspond to algebra readings with
convolution multiplication. This identifies a torsion subgroup of scheme
points with the input of the integral Hopf-closure theorem. -/
def affinePointEquiv (B : Type) [CommRing B] [Algebra R B] :
    letI := affineHopfAlgebra R C
    Multiplicative (specOver R B ⟶ specOver R C) ≃* WithConv (C →ₐ[R] B) := by
  letI := affineHopfAlgebra R C
  refine
    { toFun := fun x ↦ WithConv.toConv (represent R C x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (specOver.map x.ofConv)
      left_inv := fun x ↦ congrArg Multiplicative.ofAdd (spec_represent R C x.toAdd)
      right_inv := fun x ↦ congrArg WithConv.toConv
        (specOver.map_bijective.injective (spec_represent R C (specOver.map x.ofConv)))
      map_mul' := fun x y ↦ ?_ }
  apply WithConv.ofConv_injective
  change represent R C (x.toAdd + y.toAdd) =
    ((Algebra.TensorProduct.lmul' R).comp (Algebra.TensorProduct.map (represent R C x.toAdd)
      (represent R C y.toAdd))).comp (affineComul R C)
  rw [← productMap_eq_comp_map, affineComul, comp_pointSum, productMap_left, productMap_right]
  apply specOver.map_bijective.injective
  simp

variable {F : Type} [Field F] [ModuleObj F (specOver R C)]

/-- Pullback of scalar multiplication. -/
def affineScalar (u : F) : C →ₐ[R] C := represent R C (u • 𝟙 (specOver R C))

@[simp] theorem spec_affineScalar (u : F) :
    specOver.map (affineScalar R C u) = u • 𝟙 (specOver R C) := spec_represent ..

/-- Scalar multiplication respects addition and the origin, hence acts by
bialgebra endomorphisms on the coordinate ring. -/
def affineScalarBialgHom (u : F) :
    letI := affineBialgebra R C
    C →ₐc[R] C := by
  letI := affineBialgebra R C
  apply BialgHom.ofAlgHom (affineScalar R C u)
  · change (affineCounit R C).comp _ = affineCounit R C
    apply specOver.map_bijective.injective
    simp [affineCounit, ← specOver.map_comp]
  · change (Algebra.TensorProduct.map _ _).comp (affineComul R C) = (affineComul R C).comp _
    simp only [affineComul, comp_pointSum, map_comp_includeLeft, map_comp_includeRight]
    apply specOver.map_bijective.injective
    simp [← specOver.map_comp, ModuleObj.comp_smul, smul_add]

/-- The bialgebra action in Raynaud §1.2, constructed from the native
functorial F-vector scheme. -/
def affineVectorSpaceAction :
    letI := affineBialgebra R C
    _root_.Raynaud.VectorSpaceAction F R C := by
  letI := affineBialgebra R C
  refine
    { act := affineScalarBialgHom R C
      act_one := ?_
      act_mul := ?_
      act_add := ?_
      act_zero := ?_ }
  · apply BialgHom.coe_toAlgHom_injective
    change affineScalar R C (1 : F) = AlgHom.id R C
    apply specOver.map_bijective.injective
    simp
  · intro u v
    apply BialgHom.coe_toAlgHom_injective
    change affineScalar R C (u * v) = (affineScalar R C u).comp (affineScalar R C v)
    apply specOver.map_bijective.injective
    simp [← specOver.map_comp, ModuleObj.comp_smul, mul_smul, smul_comm u v]
  · intro u v
    suffices h : (productMap (affineScalar R C u) (affineScalar R C v)).comp (affineComul R C) =
        affineScalar R C (u + v) by
      rw [productMap_eq_comp_map] at h
      exact congrArg AlgHom.toLinearMap h
    apply specOver.map_bijective.injective
    simp [affineComul, productMap_left, productMap_right, add_smul]
  · suffices h : affineScalar R C (0 : F) = (Algebra.ofId R C).comp (affineCounit R C) from
      congrArg AlgHom.toLinearMap h
    apply specOver.map_bijective.injective
    simp [affineCounit, ← specOver.map_comp]

/-- On coordinates the vector-scheme action pulls back the scalar morphism. -/
theorem affineVectorSpaceAction_apply (u : F) (x : C) :
    letI := affineBialgebra R C
    (affineVectorSpaceAction R C).act u x = affineScalar R C u x := rfl

end New.Raynaud
