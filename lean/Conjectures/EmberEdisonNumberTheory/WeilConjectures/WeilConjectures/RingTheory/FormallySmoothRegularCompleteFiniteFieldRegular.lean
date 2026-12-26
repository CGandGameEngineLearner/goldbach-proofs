/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.FormallySmoothAdic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.FormallySmoothAdicClosedFiber
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.RegularLocalOfFlatWithRegularClosedFiber
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.RegularLocalLocalization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.GeometricallyRegularFieldExtension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.FormallySmoothRegularCompletePurelyInseparableRegular
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Submodule

/-!
# Finite field base changes of a formally smooth complete algebra

A formally smooth complete local algebra `C` over a regular complete local domain `A` becomes
regular after base change to any finite extension of the fraction field of `A`.

## Implementation details

Stacks 07NQ gives flatness and geometric regularity of the closed fibre, so `C` is regular
(031E, 0AFS). The generic fibre is Noetherian by localization. Purely inseparable extensions are
handled by `FormallySmoothRegularCompletePurelyInseparableRegular`, which gives geometric
regularity of the generic fibre; Stacks 0381 then covers arbitrary finite extensions.

## References

* [Stacks, Tag 07PM] (last two paragraphs)
* [Stacks, Tags 0381, 07NQ, 031E, 0AFS]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v w

namespace Algebra

/-- A formally smooth complete local algebra over a regular complete local domain
becomes regular after every finite extension `L` of the base fraction field: `L ⊗[A] C` is
regular. -/
theorem isRegularRing_tensorProduct_of_formallySmoothAdic_regular_complete
    (A : Type u) (C : Type v) (K : Type u) (L : Type w)
    [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [CommRing C] [IsLocalRing C] [IsNoetherianRing C]
    [Field K] [Field L] [Algebra A C] [Algebra A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsFractionRing A K] [Module.Finite K L]
    [IsLocalHom (algebraMap A C)]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [IsAdicComplete (IsLocalRing.maximalIdeal C) C]
    (hfs : FormallySmoothAdic A C (IsLocalRing.maximalIdeal C)) :
    IsRegularRing (TensorProduct A L C)  := by
  have halg : (algebraMap A C).toAlgebra = (inferInstance : Algebra A C) :=
    toAlgebra_algebraMap
  have hfs' : letI : Algebra A C := (algebraMap A C).toAlgebra
      FormallySmoothAdic A C (IsLocalRing.maximalIdeal C) := halg.symm ▸ hfs
  obtain ⟨hflat, hclosed⟩ :=
    RingHom.flat_and_isGeometricallyRegular_closedFiber_of_formallySmoothAdic
      (algebraMap A C) hfs'
  let k := A ⧸ IsLocalRing.maximalIdeal A
  let I := (IsLocalRing.maximalIdeal A).map (algebraMap A C)
  let F := C ⧸ I
  let : Field k := Ideal.Quotient.field _
  let : Algebra k F := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal C).ne_top
    (IsLocalRing.map_maximalIdeal_le (algebraMap A C))
  have : Nontrivial F := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing F :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hclosed' : IsGeometricallyRegular k F := by
    convert hclosed using 1
    apply algebra_ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have : IsRegularRing (TensorProduct k k F) :=
    isRegularRing_tensorProduct_of_isGeometricallyRegular hclosed' k
      (IntermediateField.fg_top k k)
  have : IsRegularRing F := IsRegularRing.of_ringEquiv (Algebra.TensorProduct.lid k F).toRingEquiv
  have : IsRegularLocalRing F := IsRegularLocalRing.of_isRegularRing_of_isLocalRing F
  have : IsRegularLocalRing C :=
    IsRegularLocalRing.of_flat_of_regular_closedFiber (algebraMap A C) hflat inferInstance
  have : IsRegularRing C :=
    (IsRegularLocalRing.localization_at_prime_and_isRegularRing
      (IsLocalRing.maximalIdeal C)).2
  have hgeom : IsGeometricallyRegular K (TensorProduct A K C) := by
    refine ⟨?_, ?_⟩
    · let : Algebra C (TensorProduct A C K) := Algebra.TensorProduct.leftAlgebra
      have : IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors A))
          (TensorProduct A C K) := IsLocalization.tensor (S := C) (A := K) _
      have := IsLocalization.isNoetherianRing
        (Algebra.algebraMapSubmonoid C (nonZeroDivisors A)) (TensorProduct A C K)
        (inferInstance : IsNoetherianRing C)
      exact isNoetherianRing_of_ringEquiv (TensorProduct A C K)
        (Algebra.TensorProduct.comm A C K).toRingEquiv
    · intro E _ _ _ _
      let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
      have : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq' rfl
      have : IsRegularRing (TensorProduct A E C) :=
        isRegularRing_tensorProduct_of_formallySmoothAdic_regular_complete_purelyInseparable
          A C K E hfs
      exact IsRegularRing.of_ringEquiv
        (Algebra.TensorProduct.cancelBaseChange A K E E C).symm.toRingEquiv
  have : IsRegularRing (TensorProduct K L (TensorProduct A K C)) :=
    isRegularRing_tensorProduct_of_isGeometricallyRegular hgeom L
      (IntermediateField.fg_top K L)
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A K L L C).toRingEquiv

end Algebra
