import Lib.General.Geometry.PointsOfProperSchemes
import Lib.Shimura.AbelianScheme.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The evaluation tensor of a finite free group scheme -/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety Module Algebra.TensorProduct
open scoped TensorProduct Classical
namespace ERH.Colmez

section Bases

variable {R B D ι : Type*} [CommRing R] [CommRing B] [CommRing D] [Algebra R B]
  [Algebra R D] [Fintype ι] (b : Basis ι R B) (t : Basis ι R D)

/-- Coevaluation written in corresponding integral bases. -/
def kernelBasisTensor : B ⊗[R] D := ∑ i, b i ⊗ₜ[R] t i

theorem kernelBasisTensor_identity [DecidableEq ι] (E : D ≃ₗ[R] Module.Dual R B)
    (h : ∀ i j, E (t i) (b j) = if j = i then 1 else 0) :
    dualTensorHom R B B ((E.toLinearMap.rTensor B)
      ((TensorProduct.comm R B D) (kernelBasisTensor b t))) = LinearMap.id := by
  apply b.ext
  intro j
  simp only [kernelBasisTensor, map_sum, TensorProduct.comm_tmul, LinearMap.rTensor_tmul,
    dualTensorHom_apply, LinearMap.sum_apply, LinearMap.id_apply]
  change ∑ i, E (t i) (b j) • b i = b j
  simp [h, ite_smul]

theorem kernelBasisTensor_at (s : B →ₐ[R] R) :
    productMap ((Algebra.ofId R D).comp s) (AlgHom.id R D) (kernelBasisTensor b t) =
      ∑ i, algebraMap R D (s (b i)) * t i := by
  simp [kernelBasisTensor, productMap_apply_tmul]

end Bases

variable {R B D : Type} [CommRing R] [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
  {A : Over (Spec (CommRingCat.of R))} [AddObj A]

/-- The tensor defines a unit character in the kernel variable on all affine tests.
Its other variable is a point of the dual coordinate algebra. -/
def IsKernelEvaluationTensor (j : specOver R B ⟶ A) (w : B ⊗[R] D) : Prop :=
  IsUnit w ∧ ∀ (T : Type) [CommRing T] [Algebra R T] (a b c : B →ₐ[R] T) (t : D →ₐ[R] T),
    specOver.map c ≫ j = specOver.map a ≫ j + specOver.map b ≫ j →
    productMap c t w = productMap a t w * productMap b t w

end ERH.Colmez
