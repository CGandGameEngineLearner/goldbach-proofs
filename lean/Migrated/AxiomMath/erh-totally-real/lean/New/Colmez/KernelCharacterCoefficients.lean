import New.Colmez.AffineKernelTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The equations for a kernel character in an integral basis -/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety Module Algebra.TensorProduct
open scoped TensorProduct Classical
namespace ERH.Colmez

variable {R B T : Type} [CommRing R] [CommRing B] [CommRing T] [Algebra R B] [Algebra R T]
  {ι : Type} [Fintype ι] (b : Basis ι R B)

/-- The coefficients of a function on the kernel over the test algebra `T`. -/
def kernelCoeffs (v : B ⊗[R] T) (i : ι) : T :=
  TensorProduct.equivFinsuppOfBasisLeft b v i

theorem kernelCoeffs_sum (v : B ⊗[R] T) : ∑ i, b i ⊗ₜ[R] kernelCoeffs b v i = v := by
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := T) b
  calc
    _ = (e v).sum (fun i (x : T) ↦ b i ⊗ₜ[R] x) :=
      ((e v).sum_fintype (fun i (x : T) ↦ b i ⊗ₜ[R] x) (fun i ↦ TensorProduct.tmul_zero T (b i))).symm
    _ = e.symm (e v) := (TensorProduct.equivFinsuppOfBasisLeft_symm_apply b (e v)).symm
    _ = v := e.symm_apply_apply v

/-- Read the addition identity in the two basis coordinates of the kernel square. -/
theorem kernelCoeffs_multiplication (Δ : B →ₐ[R] B ⊗[R] B) {v : B ⊗[R] T}
    (law : Algebra.TensorProduct.map Δ (AlgHom.id R T) v =
      Algebra.TensorProduct.map (includeLeft : B →ₐ[R] B ⊗[R] B) (AlgHom.id R T) v *
      Algebra.TensorProduct.map (includeRight : B →ₐ[R] B ⊗[R] B) (AlgHom.id R T) v) (i j : ι) :
    ∑ k, (b.tensorProduct b).repr (Δ (b k)) (i,j) • kernelCoeffs b v k =
      kernelCoeffs b v i * kernelCoeffs b v j := by
  conv at law => lhs; rw [← kernelCoeffs_sum b v]
  conv at law => rhs; rw [← kernelCoeffs_sum b v]
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := T) (b.tensorProduct b)
  have val := congrArg (fun z ↦ e z (i,j)) law
  simpa [e,map_sum,Finset.sum_mul,Finset.mul_sum,Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
    Basis.tensorProduct_repr_tmul_apply,Finsupp.single_apply,ite_smul] using val

/-- The zero section evaluates a normalized character to one. -/
theorem kernelCoeffs_unit (ε : B →ₐ[R] R) {v : B ⊗[R] T}
    (one : productMap ((Algebra.ofId R T).comp ε) (AlgHom.id R T) v = 1) :
    ∑ i, ε (b i) • kernelCoeffs b v i = 1 := by
  conv at one => lhs; rw [← kernelCoeffs_sum b v]
  simpa [productMap_apply_tmul, Algebra.smul_def] using one

variable {A : Over (Spec (CommRingCat.of R))} [AddObj A] {j : specOver R B ⟶ A}

/-- The two universal points of the kernel square test the multiplication equation
without a flatness assumption on the parameter algebra. -/
theorem kernelTensor_comul {w : B ⊗[R] T} (hw : IsKernelEvaluationTensor j w)
    (Δ : B →ₐ[R] B ⊗[R] B)
    (hΔ : specOver.map Δ ≫ j = specOver.map (includeLeft : B →ₐ[R] B ⊗[R] B) ≫ j +
      specOver.map (includeRight : B →ₐ[R] B ⊗[R] B) ≫ j) :
    Algebra.TensorProduct.map Δ (AlgHom.id R T) w =
      Algebra.TensorProduct.map (includeLeft : B →ₐ[R] B ⊗[R] B) (AlgHom.id R T) w *
      Algebra.TensorProduct.map (includeRight : B →ₐ[R] B ⊗[R] B) (AlgHom.id R T) w := by
  let l : B →ₐ[R] B ⊗[R] B := includeLeft
  let r : B →ₐ[R] B ⊗[R] B := includeRight
  let U := (B ⊗[R] B) ⊗[R] T
  let g : B ⊗[R] B →ₐ[R] U := includeLeft
  let t : T →ₐ[R] U := includeRight
  have ev (x : B →ₐ[R] B ⊗[R] B) (v : B ⊗[R] T) : productMap (g.comp x) t v =
      Algebra.TensorProduct.map x (AlgHom.id R T) v := by
    induction v using TensorProduct.inductionOn with
    | tmul z y =>
      change (x z ⊗ₜ[R] (1 : T)) * ((1 : B ⊗[R] B) ⊗ₜ[R] y) = _
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add a b ha hb => simp only [map_add,ha,hb]
  have hh := congrArg (specOver.map g ≫ ·) hΔ
  have law := hw.2 U (g.comp l) (g.comp r) (g.comp Δ) t (by
    simpa only [l,r,specOver.map_comp_assoc,comp_add] using hh)
  simpa only [ev,l,r] using law

theorem kernelTensor_counit {w : B ⊗[R] T} (hw : IsKernelEvaluationTensor j w)
    (ε : B →ₐ[R] R) (hε : specOver.map ε ≫ j = 0) :
    productMap ((Algebra.ofId R T).comp ε) (AlgHom.id R T) w = 1 := by
  let e := (Algebra.ofId R T).comp ε
  have he : specOver.map e ≫ j = 0 := by
    simpa only [e,specOver.map_comp_assoc,comp_zero] using congrArg (specOver.map (Algebra.ofId R T) ≫ ·) hε
  have law := hw.2 T e e e (AlgHom.id R T) (by rw [he,zero_add])
  exact (hw.1.map (productMap e (AlgHom.id R T))).mul_left_inj.mp
    (show productMap e (AlgHom.id R T) w * productMap e (AlgHom.id R T) w =
       1 * productMap e (AlgHom.id R T) w by rw [← law,one_mul])

end ERH.Colmez
