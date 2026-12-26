/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.GRing
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Geometric regularity of the closed fibre of a local completion

The closed fibre of the completion of a Noetherian local ring is geometrically regular.

## Implementation details

The closed fibre is identified with the residue field as an algebra over itself, via the
evaluation of the completion at level one. Its base change to any finite purely inseparable
extension `k'` is `k'` itself, hence regular.

## References

* [Stacks, Tag 07PX]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v

open scoped TensorProduct

namespace AdicCompletion

/-- The closed fibre of a Noetherian local ring's completion is geometrically regular. -/
theorem isGeometricallyRegular_closedFiber
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] :
    Algebra.IsGeometricallyRegular (IsLocalRing.maximalIdeal A).ResidueField
      ((IsLocalRing.maximalIdeal A).Fiber (AdicCompletion (IsLocalRing.maximalIdeal A) A)) := by
  classical
  let m := IsLocalRing.maximalIdeal A
  let B := AdicCompletion m A
  let k := m.ResidueField
  let qk : (A ⧸ m) ≃ₐ[A] k := AlgEquiv.ofBijective (IsScalarTower.toAlgHom A (A ⧸ m) k)
    m.bijective_algebraMap_quotient_residueField
  let eq : (B ⧸ m.map (algebraMap A B)) ≃ₐ[A] (A ⧸ m) :=
    (Ideal.quotientEquivAlgOfEq A
      (AdicCompletion.ker_evalOneₐ_eq_map m m.fg_of_isNoetherianRing).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (AdicCompletion.evalOneₐ_surjective m))
  let eA : (k ⊗[A] B) ≃ₐ[A] k :=
    (Algebra.TensorProduct.congr qk.symm (AlgEquiv.refl : B ≃ₐ[A] B)).trans
      (((Algebra.TensorProduct.quotIdealMapEquivQuotTensor B m).symm.restrictScalars A).trans
        (eq.trans qk))
  let e : (k ⊗[A] B) ≃ₐ[k] k :=
    AlgEquiv.extendScalarsOfSurjective m.algebraMap_residueField_surjective eA
  have : IsNoetherianRing (k ⊗[A] B) := isNoetherianRing_of_ringEquiv k e.symm.toRingEquiv
  refine ⟨inferInstance, ?_⟩
  intro k' _ _ _ _
  let e' : k' ⊗[k] (k ⊗[A] B) ≃ₐ[k] k' :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : k' ≃ₐ[k] k') e).trans
      ((Algebra.TensorProduct.rid k k' k').restrictScalars k)
  exact IsRegularRing.of_ringEquiv e'.symm.toRingEquiv

end AdicCompletion
