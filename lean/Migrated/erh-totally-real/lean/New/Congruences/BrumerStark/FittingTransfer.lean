import Lib.General.Algebra.FittingIdealOfModule
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Fitting ideals over `O[X]`: transfer along equivariant surjections and from an abelian group

For `ERH.DasguptaKakdeOddInput` (the step from the Selmer module to the dual of the ray class
group in the proof of Corollary 3.6 of Dasgupta–Kakde, *Ann. of Math.* 197 (2023)).
`New.OddPart.StrongBrumerStarkStatement` is a membership in the Fitting ideal over `O[X]` of a
module `N` on which `X` acts through an endomorphism `ν` (`Module.AEval' ν`).

* `fitt_aeval_le_of_surjective`: an `O`-linear surjection that intertwines the two endomorphisms
  gives an inclusion of Fitting ideals over `O[X]`;
* `tensorEnd O γ`: the endomorphism `1 ⊗ γ` of `O ⊗[ℤ] A`, for an abelian group `A` with an
  endomorphism `γ`;
* `fitt_tensor_le_of_span`: if `j : A →+ N` is additive, intertwines `γ` and `ν`, and its image
  spans `N` over `O`, then `Fitt_{O[X]}(O ⊗ A) ⊆ Fitt_{O[X]}(N)`.

The last statement is what turns a theorem on `Sel ⊗ ℤ_ℓ` into one on the module of
`StrongBrumerStarkStatement`, with `j` the map `New.BrumerStark.classProj` composed with the
class field theory dictionary.
-/

open Polynomial TensorProduct

namespace New.BrumerStark

variable {O : Type} [CommRing O]

/-- **Fitting ideals over `O[X]` along an equivariant surjection.** -/
theorem fitt_aeval_le_of_surjective {V W : Type*} [AddCommGroup V] [Module O V] [AddCommGroup W]
    [Module O W] (A : V →ₗ[O] V) (B : W →ₗ[O] W) (f : V →ₗ[O] W)
    (hf : ∀ x, f (A x) = B (f x)) (hsurj : Function.Surjective f)
    [Module.Finite O[X] (Module.AEval' A)] [Module.Finite O[X] (Module.AEval' B)] :
    New.Selmer.fitt O[X] (Module.AEval' A) ≤ New.Selmer.fitt O[X] (Module.AEval' B) := by
  let F : Module.AEval' A →ₗ[O[X]] Module.AEval' B :=
    LinearMap.ofAEval A ((Module.AEval'.of B).toLinearMap ∘ₗ f) fun m ↦ by
      change Module.AEval'.of B (f (A m)) = X • Module.AEval'.of B (f m)
      rw [Module.AEval'.X_smul_of, hf]
  refine New.Selmer.fitt_le_of_surjective F fun w ↦ ?_
  obtain ⟨v, hv⟩ := hsurj ((Module.AEval'.of B).symm w)
  refine ⟨Module.AEval'.of A v, ?_⟩
  change Module.AEval'.of B (f ((Module.AEval'.of A).symm (Module.AEval'.of A v))) = w
  rw [LinearEquiv.symm_apply_apply, hv, LinearEquiv.apply_symm_apply]

/-- The endomorphism `1 ⊗ γ` of `O ⊗[ℤ] A`. -/
noncomputable abbrev tensorEnd (O : Type) [CommRing O] {A : Type*} [AddCommGroup A]
    (γ : A →+ A) : O ⊗[ℤ] A →ₗ[O] O ⊗[ℤ] A :=
  γ.toIntLinearMap.baseChange O

/-- **From an abelian group to an `O`-module.** If `j : A →+ N` intertwines an endomorphism `γ`
of the abelian group `A` with an `O`-linear endomorphism `ν` of `N`, and the image of `j` spans
`N` over `O`, then the Fitting ideal over `O[X]` of `O ⊗[ℤ] A` (with `X` acting as `1 ⊗ γ`) is
contained in that of `N` (with `X` acting as `ν`). -/
theorem fitt_tensor_le_of_span {A : Type*} [AddCommGroup A] (γ : A →+ A) {N : Type*}
    [AddCommGroup N] [Module O N] (ν : N →ₗ[O] N) (j : A →+ N) (hj : ∀ a, j (γ a) = ν (j a))
    (hspan : Submodule.span O (Set.range j) = ⊤)
    [Module.Finite O[X] (Module.AEval' (tensorEnd O γ))] [Module.Finite O[X] (Module.AEval' ν)] :
    New.Selmer.fitt O[X] (Module.AEval' (tensorEnd O γ)) ≤
      New.Selmer.fitt O[X] (Module.AEval' ν) := by
  let J : O ⊗[ℤ] A →ₗ[O] N := j.toIntLinearMap.liftBaseChange O
  have hJ : ∀ (r : O) (a : A), J (r ⊗ₜ a) = r • j a := fun _ _ ↦ rfl
  refine fitt_aeval_le_of_surjective _ ν J (fun x ↦ ?_) ?_
  · induction x using TensorProduct.inductionOn with
    | tmul r a =>
      rw [LinearMap.baseChange_tmul, hJ, hJ, map_smul]
      congr 1
      exact hj a
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨1 ⊗ₜ a, by rw [hJ, one_smul]⟩

end New.BrumerStark
