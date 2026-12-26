/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Detecting surjectivity modulo a Jacobson ideal

A form of Nakayama's lemma: a linear map onto a finite module is surjective if it is surjective
after reduction modulo an ideal contained in the Jacobson radical.

## References

* [Stacks, Tag 00DV]
* [Stacks, Tag 0BCB]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v

open CategoryTheory

namespace ModuleCat

/-- Surjectivity modulo an ideal in the Jacobson radical detects surjectivity onto a finite module.
-/
theorem surjective_of_extendScalars_mod_ideal {R : Type u} [CommRing R]
    (I : Ideal R) (hunits : ∀ x : I, IsUnit (1 + (x : R)))
    (M N : ModuleCat.{max u v} R) [Module.Finite R N] (f : M ⟶ N)
    (hf : Function.Surjective ((ModuleCat.extendScalars (Ideal.Quotient.mk I)).map f)) :
    Function.Surjective f := by
  have hI : I ≤ Ring.jacobson R := by
    intro x hx
    apply Ring.mem_jacobson_iff.mpr
    intro y
    simpa only [add_comm] using hunits ⟨x * y, I.mul_mem_right y hx⟩
  apply LinearMap.surjective_of_surjective_comp_mkQ f.hom I hI
  intro z
  obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (I • (⊤ : Submodule R N)) z
  let eM := TensorProduct.quotTensorEquivQuotSMul M I
  let eN := TensorProduct.quotTensorEquivQuotSMul N I
  obtain ⟨t, ht⟩ := hf ((1 : R ⧸ I) ⊗ₜ[R] n)
  obtain ⟨m, hm⟩ := Submodule.mkQ_surjective (I • (⊤ : Submodule R M)) (eM t)
  change Submodule.Quotient.mk m = eM t at hm
  have ht' : t = (1 : R ⧸ I) ⊗ₜ[R] m := by
    apply eM.injective
    simpa only [eM, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul] using hm.symm
  refine ⟨m, ?_⟩
  rw [ht'] at ht
  have he := congrArg eN ht
  change eN ((LinearMap.baseChange (R ⧸ I) f.hom) ((1 : R ⧸ I) ⊗ₜ[R] m)) =
    eN ((1 : R ⧸ I) ⊗ₜ[R] n) at he
  simpa only [eN, LinearMap.baseChange_tmul,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, LinearMap.comp_apply,
    Submodule.mkQ_apply] using he

end ModuleCat
