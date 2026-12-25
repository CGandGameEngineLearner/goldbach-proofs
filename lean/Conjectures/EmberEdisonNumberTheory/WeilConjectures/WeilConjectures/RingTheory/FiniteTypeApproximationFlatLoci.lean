/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.FiniteTypeApproximationFlatPoint
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.FlatLocalizedModuleBaseChange
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.OpenFlatLocus

/-! # Flat loci in a finite-type approximation

Given a directed system of finite-type models `A_i → B_i`, `D_i` of a flat module `M` over
`R → S`, the flat loci `U_i ⊆ Spec B_i` of `D_i` over `A_i` are open, stable under the
transition maps, and every prime of `S` contracts into some `U_i`.

## Implementation details

`U_i` is the full flat locus, which is open by Tag 00RC. Stability under transitions uses that
base change and localization preserve flatness. The covering property is
`Algebra.exists_flat_finiteType_approximation_point`. No compactness or unit-relation descent
is performed here.

## References

* [Stacks, Tag 02JO]
* [Stacks, Tag 00R6]
* [Stacks, Tag 00RC]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Algebra

private theorem localized_restrict_eq {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module S M] (f : R →+* S) (T : Submonoid S) :
    letI := f.toAlgebra
    letI : Module R M := Module.compHom M f
    letI : IsScalarTower R S M := IsScalarTower.of_compHom _ _ _
    (inferInstance : Module R (LocalizedModule T M)) =
      Module.compHom (LocalizedModule T M) f := by
  let := f.toAlgebra
  let : Module R M := Module.compHom M f
  have : IsScalarTower R S M := IsScalarTower.of_compHom _ _ _
  apply Module.ext'
  intro r x
  induction x using LocalizedModule.induction_on with
  | h m t =>
    change r • LocalizedModule.mk m t = f r • LocalizedModule.mk m t
    rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk]
    rfl

/-- Flat loci in a supplied approximation are open, persistent, and cover the limit:
there are open sets `U_i ⊆ Spec B_i` at whose points `D_i` is flat over `A_i`, with
`comap⁻¹ U_i ⊆ U_j` for `i ≤ j`, such that every prime of `S` contracts into some `U_i`.
-/
theorem exists_flat_finiteType_approximation_loci
    (R S : Type u) (M : Type v) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    (A B : Λ ⥤ CommRingCat.{u}) (η : A ⟶ B)
      (π : A ⟶ (Functor.const Λ).obj (CommRingCat.of R))
      (κ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S))
      (D : Λ ⥤ AddCommGrpCat.{v})
      (ν : D ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M))
    [∀ i : Λ, Module (B.obj i) (D.obj i)]
    (hmodel :
      -- (1) the three colimits, compatible with `R → S` and the module actions
      Nonempty (IsColimit (Cocone.mk (CommRingCat.of R) π)) ∧
      Nonempty (IsColimit (Cocone.mk (CommRingCat.of S) κ)) ∧
      Nonempty (IsColimit (Cocone.mk (AddCommGrpCat.of M) ν)) ∧
      (∀ i, η.app i ≫ κ.app i = π.app i ≫ CommRingCat.ofHom (algebraMap R S)) ∧
      (∀ (i j : Λ) (h : i ≤ j) (y : B.obj i) (x : D.obj i),
        (D.map (homOfLE h)).hom (y • x) =
          (B.map (homOfLE h)).hom y • (D.map (homOfLE h)).hom x) ∧
      (∀ i (y : B.obj i) (x : D.obj i),
        (@AddCommGrpCat.Hom.hom _ (AddCommGrpCat.of M) (ν.app i)) (y • x) =
          (@CommRingCat.Hom.hom _ (CommRingCat.of S) (κ.app i)) y •
            (@AddCommGrpCat.Hom.hom _ (AddCommGrpCat.of M) (ν.app i)) x) ∧
      -- (2) finiteness of the stages
      (∀ i, Algebra.FiniteType ℤ (A.obj i)) ∧
      (∀ i, letI := (η.app i).hom.toAlgebra; Algebra.FiniteType (A.obj i) (B.obj i)) ∧
      (∀ i, Module.Finite (B.obj i) (D.obj i)) ∧
      -- (3) transition base changes
      (∀ (i j : Λ) (h : i ≤ j),
        letI := (η.app i).hom.toAlgebra
        letI := (A.map (homOfLE h)).hom.toAlgebra
        ∃ e : B.obj i ⊗[A.obj i] A.obj j ≃+* B.obj j,
          ∀ (x : B.obj i) (y : A.obj j),
            e (x ⊗ₜ[A.obj i] y) = (B.map (homOfLE h)).hom x * (η.app j).hom y) ∧
      (∀ (i j : Λ) (h : i ≤ j),
        letI := (B.map (homOfLE h)).hom.toAlgebra
        ∃ e : B.obj j ⊗[B.obj i] D.obj i ≃ₗ[B.obj j] D.obj j,
          ∀ (y : B.obj j) (x : D.obj i),
            e (y ⊗ₜ[B.obj i] x) = y • (D.map (homOfLE h)).hom x) ∧
      -- (4) base changes to the limit
      (∀ i,
        letI := (η.app i).hom.toAlgebra
        letI := (@CommRingCat.Hom.hom _ (CommRingCat.of R) (π.app i)).toAlgebra
        ∃ e : B.obj i ⊗[A.obj i] R ≃+* S,
          ∀ (x : B.obj i) (y : R),
            e (x ⊗ₜ[A.obj i] y) =
              (@CommRingCat.Hom.hom _ (CommRingCat.of S) (κ.app i)) x * algebraMap R S y) ∧
      (∀ i,
        letI := (@CommRingCat.Hom.hom _ (CommRingCat.of S) (κ.app i)).toAlgebra
        ∃ e : S ⊗[B.obj i] D.obj i ≃ₗ[S] M,
          ∀ (y : S) (x : D.obj i),
            e (y ⊗ₜ[B.obj i] x) = y • (@AddCommGrpCat.Hom.hom _ (AddCommGrpCat.of M) (ν.app i)) x))
    (hflat : letI : Module R M := Module.compHom M (algebraMap R S)
      Module.Flat R M) :
    ∃ U : (i : Λ) → Set (PrimeSpectrum (B.obj i)),
      (∀ i, IsOpen (U i)) ∧
      (∀ i (q : PrimeSpectrum (B.obj i)), q ∈ U i →
        letI : Module (A.obj i) (LocalizedModule q.asIdeal.primeCompl (D.obj i)) :=
          Module.compHom _ (η.app i).hom
        Module.Flat (A.obj i) (LocalizedModule q.asIdeal.primeCompl (D.obj i))) ∧
      (∀ (i j : Λ) (h : i ≤ j),
        PrimeSpectrum.comap (B.map (homOfLE h)).hom ⁻¹' U i ⊆ U j) ∧
      (∀ q : PrimeSpectrum S, ∃ i, PrimeSpectrum.comap (κ.app i).hom q ∈ U i) := by
  classical
  let U : (i : Λ) → Set (PrimeSpectrum (B.obj i)) := fun i ↦
    {q | letI : Module (A.obj i) (LocalizedModule q.asIdeal.primeCompl (D.obj i)) :=
        Module.compHom _ (η.app i).hom
      Module.Flat (A.obj i) (LocalizedModule q.asIdeal.primeCompl (D.obj i))}
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro i
    let := (η.app i).hom.toAlgebra
    let : Module (A.obj i) (D.obj i) := Module.compHom _ (η.app i).hom
    have : IsScalarTower (A.obj i) (B.obj i) (D.obj i) :=
      IsScalarTower.of_compHom _ _ _
    have : Algebra.FiniteType ℤ (A.obj i) := hmodel.2.2.2.2.2.2.1 i
    have : Algebra.FiniteType (A.obj i) (B.obj i) := hmodel.2.2.2.2.2.2.2.1 i
    have : Module.Finite (B.obj i) (D.obj i) := hmodel.2.2.2.2.2.2.2.2.1 i
    have : IsNoetherianRing (A.obj i) := Algebra.FiniteType.isNoetherianRing ℤ _
    have : IsNoetherianRing (B.obj i) := Algebra.FiniteType.isNoetherianRing (A.obj i) _
    have : Algebra.FinitePresentation (A.obj i) (B.obj i) :=
      Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have : Module.FinitePresentation (B.obj i) (D.obj i) :=
      Module.finitePresentation_of_finite _ _
    have hU : U i = {q : PrimeSpectrum (B.obj i) | Module.Flat (A.obj i)
        (LocalizedModule q.asIdeal.primeCompl (D.obj i))} := by
      ext q
      dsimp [U]
      rw [← localized_restrict_eq (η.app i).hom q.asIdeal.primeCompl]
    rw [hU]
    exact Module.isOpen_setOf_flat_localizedModule
      (R := A.obj i) (S := B.obj i) (M := D.obj i)
  · intro i q hq
    exact hq
  · intro i j h q hq
    let := (η.app i).hom.toAlgebra
    let := (A.map (homOfLE h)).hom.toAlgebra
    let := (η.app j).hom.toAlgebra
    let := (B.map (homOfLE h)).hom.toAlgebra
    let : Algebra (A.obj i) (B.obj j) :=
      ((B.map (homOfLE h)).hom.comp (η.app i).hom).toAlgebra
    have : IsScalarTower (A.obj i) (B.obj i) (B.obj j) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower (A.obj i) (A.obj j) (B.obj j) :=
      IsScalarTower.of_algebraMap_eq' (by
        exact congrArg CommRingCat.Hom.hom (η.naturality (homOfLE h)).symm)
    obtain ⟨e, he⟩ := hmodel.2.2.2.2.2.2.2.2.2.1 i j h
    let e' : A.obj j ⊗[A.obj i] B.obj i ≃ₐ[A.obj j] B.obj j :=
      { (Algebra.TensorProduct.comm (A.obj i) (A.obj j) (B.obj i)).toRingEquiv.trans e
        with
        commutes' := by
          intro a
          change e ((1 : B.obj i) ⊗ₜ[A.obj i] a) = (η.app j).hom a
          rw [he, map_one, one_mul] }
    have : Algebra.IsPushout (A.obj i) (A.obj j) (B.obj i) (B.obj j) := by
      constructor
      apply IsBaseChange.of_equiv e'.toLinearEquiv
      intro b
      change e (b ⊗ₜ[A.obj i] (1 : A.obj j)) = (B.map (homOfLE h)).hom b
      rw [he, map_one, mul_one]
    let : Module (A.obj i) (D.obj i) := Module.compHom _ (η.app i).hom
    have : IsScalarTower (A.obj i) (B.obj i) (D.obj i) :=
      IsScalarTower.of_compHom _ _ _
    let : Module (A.obj j) (D.obj j) := Module.compHom _ (η.app j).hom
    have : IsScalarTower (A.obj j) (B.obj j) (D.obj j) :=
      IsScalarTower.of_compHom _ _ _
    obtain ⟨eD, _⟩ := hmodel.2.2.2.2.2.2.2.2.2.2.1 i j h
    dsimp [U] at hq ⊢
    rw [← localized_restrict_eq (η.app i).hom] at hq
    rw [← localized_restrict_eq (η.app j).hom]
    exact Module.Flat.localizedModule_of_isPushout
      (A := A.obj i) (R := A.obj j) eD q hq
  · exact exists_flat_finiteType_approximation_point R S M A B η π κ D ν hmodel hflat


end Algebra
