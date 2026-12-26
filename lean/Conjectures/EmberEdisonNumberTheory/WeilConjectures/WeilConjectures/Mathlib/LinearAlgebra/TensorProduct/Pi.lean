/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coordinates in `M ⊗ R^n`

Formulas for the coordinates `TensorProduct.piScalarRight` of elements of `M ⊗[R] (Fin n → R)`:
after applying a matrix (`TensorProduct.piScalarRight_lTensor_mulVecLin`) and for sums of
`yⱼ ⊗ eⱼ` (`TensorProduct.piScalarRight_sum_tmul_single`). If `B` is free over `R` with basis
`b`, then `x ↦ ∑ᵢ bᵢ ⊗ xᵢ` is a bijection `(ι → X) ≃ B ⊗[R] X`
(`TensorProduct.bijective_sum_tmul_of_bijective_sum`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

open scoped TensorProduct

namespace TensorProduct

/-- Coordinates of an element of `M ⊗ R^t` after applying the matrix `b`: the coordinates of
`(1 ⊗ b) z` are `∑ₘ bⱼₘ zₘ`, in terms of the coordinates `zₘ` of `z`. -/
lemma piScalarRight_lTensor_mulVecLin {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {s t : ℕ} (b : Matrix (Fin s) (Fin t) R) (z : M ⊗[R] (Fin t → R))
    (j : Fin s) :
    TensorProduct.piScalarRight R R M (Fin s) ((b.mulVecLin).lTensor M z) j =
      ∑ m, b j m • TensorProduct.piScalarRight R R M (Fin t) z m := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]
  | tmul x v =>
    simp [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]

/-- Coordinates of `∑ⱼ yⱼ ⊗ eⱼ` in `M ⊗ R^s` are the `yⱼ`. -/
lemma piScalarRight_sum_tmul_single {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {s : ℕ} (y : Fin s → M) :
    TensorProduct.piScalarRight R R M (Fin s) (∑ j, y j ⊗ₜ Pi.single j 1) = y := by
  ext i
  simp [Pi.single_apply]

/-- Let `f : R →+* B` make `B` an `R`-module with `r • b = f r * b`, and let `b : ι → B` be such
that `r ↦ ∑ᵢ f rᵢ * bᵢ` is bijective. Then `x ↦ ∑ᵢ bᵢ ⊗ xᵢ` is a bijection
`(ι → X) → B ⊗[R] X` for every `R`-module `X`. -/
lemma bijective_sum_tmul_of_bijective_sum {R B X ι : Type*} [CommRing R] [CommRing B]
    [Module R B] [AddCommGroup X] [Module R X] [Fintype ι] (f : R →+* B)
    (hf : ∀ (r : R) (c : B), r • c = f r * c) (b : ι → B)
    (hb : Function.Bijective fun r : ι → R ↦ ∑ i, f (r i) * b i) :
    Function.Bijective fun x : ι → X ↦ ∑ i, b i ⊗ₜ[R] x i := by
  classical
  let L : (ι → R) →ₗ[R] B :=
    { toFun := fun r ↦ ∑ i, f (r i) * b i
      map_add' := fun r s ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a r ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, hf,
          Finset.mul_sum, mul_assoc] }
  let e := LinearEquiv.ofBijective L hb
  have he (i : ι) : e.symm (b i) = Pi.single i 1 := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    change b i = ∑ j, f ((Pi.single i (1 : R) : ι → R) j) * b j
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  let h : B ⊗[R] X →ₗ[R] (ι → X) := TensorProduct.lift
    { toFun := fun c ↦
        { toFun := fun x i ↦ e.symm c i • x
          map_add' := fun x y ↦ by ext i; simp
          map_smul' := fun a x ↦ by
            ext i
            simp only [Pi.smul_apply, RingHom.id_apply]
            exact smul_comm _ _ _ }
      map_add' := fun c d ↦ by
        ext x i
        simp only [map_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply, add_smul]
      map_smul' := fun a c ↦ by
        ext x i
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, LinearMap.smul_apply, mul_smul] }
  have hg (x : ι → X) : h (∑ i, b i ⊗ₜ[R] x i) = x := by
    ext j
    simp only [map_sum, h, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, he]
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Ne.symm hi])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  have hh (z : B ⊗[R] X) : ∑ i, b i ⊗ₜ[R] h z i = z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw =>
      simp only [map_add, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib, hz, hw]
    | tmul c x =>
      simp only [h, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
        ← TensorProduct.smul_tmul, hf, ← TensorProduct.sum_tmul]
      congr 1
      exact (congrArg (fun t ↦ t) (e.apply_symm_apply c))
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ⟨h z, hh z⟩⟩
  rw [← hg x, ← hg y]
  exact congrArg h hxy

end TensorProduct
