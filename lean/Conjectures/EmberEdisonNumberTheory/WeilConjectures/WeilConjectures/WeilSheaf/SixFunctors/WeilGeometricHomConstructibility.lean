/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Native.Weil.NativeWeilClosedForgetful
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Native.NativeModuleConstructibilityComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.LowerShriek
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Condensed.CondensedConstantConstructibilitySupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Hom
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalars
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.Mod.Abelian
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.Adic.PadicIntModuleComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Coefficient.CoefficientHeart
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleModuleConstructiblePullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.ProEtaleModule.Def
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Defs
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.Conjugate
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.Pullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Adic.AdicConstructibilityPredicateComparison
import Mathlib.AlgebraicGeometry.Noetherian
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStar
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleIhom
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Bounded.BoundedConstructibleDevissageSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FiniteTypeDirectImageSingleBound
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FiniteTypeDirectImageSingleConstructible
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusCompatibility
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar

/-! # Geometric constructibility and internal Hom for native Weil complexes

A native Weil complex is bounded constructible exactly when its underlying complex on the geometric
fibre is, with the same cohomological support; for two Weil complexes, the underlying complexes
and their relative derived sheaf Hom have finite Tor amplitude, and the latter is bounded
constructible.

## Implementation details

The forgetful functor includes the canonical coefficient realization from native modules
into internal modules over the finite-subextension-valued condensed coefficient ring.
All derived categories are ordinary localizations. Internal Hom is the ambient relative
sheaf Hom; its inputs need not be lisse or perfect on the site.

Cohomology commutes with forgetting the invertible Frobenius structure, and the forgetful
functor reflects zero objects. The exact module equivalence identifies native finite-free
restrictions with finite scalar models, using the same strata and covers. Over a field the
equality `D_ctf = D^b_c` gives finite Tor amplitude without asserting site-perfectness, and
bounded constructibility of the relative internal Hom comes from the finite-subextension
`ℚ̄_ℓ` case of the six operations on `D_ctf`, through the comparison of constructibility
predicates. No lissity hypothesis is needed, and no Frobenius invariants of global Hom groups
are taken.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtaleWeilSheaf

set_option synthInstance.maxSize 2048

/-- The geometric forgetful functor on derived categories of native Weil sheaves: termwise
forgetting Frobenius and scalar linearity, followed by transport along the canonical coefficient
realization from native modules to internal modules over the condensed coefficient ring. -/
abbrev nativeGeometricForget (k₀ : Type u) [Field k₀] [Finite k₀]
    (ℓ : ℕ) [Fact ℓ.Prime] (X₀ : Scheme.{u})
    [X₀.Over (Spec (CommRingCat.of k₀))] :=
  nativeForget k₀ ℓ X₀ ⋙
    (ProEtale.AdicSheaf.forgetAb ℓ (X₀ ↘ Spec (CommRingCat.of k₀)).geometricFiber ⋙
      Mod.comap (ProEtale.nativeModuleCoefficientIso ℓ
        (X₀ ↘ Spec (CommRingCat.of k₀)).geometricFiber).hom).mapDerivedCategory

/-- **Geometric constructibility and internal Hom.** For a separated `k₀`-scheme of finite type
`X₀`: a native Weil complex is bounded constructible iff its underlying complex on the geometric
fibre is; its cohomology vanishes outside `[a, b]` iff that of the underlying complex does; and
for Weil complexes `K`, `L` the underlying complexes have finite Tor amplitude and their relative
derived sheaf Hom is bounded constructible of finite Tor amplitude. -/
theorem weil_geometric_hom_constructibility
    (k₀ : Type u) [Field k₀] [Finite k₀] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar k₀ ≠ ℓ)] (X₀ : Scheme.{u})
    [X₀.Over (Spec (CommRingCat.of k₀))]
    [IsSeparated (X₀ ↘ Spec (CommRingCat.of k₀))]
    [LocallyOfFiniteType (X₀ ↘ Spec (CommRingCat.of k₀))]
    [QuasiCompact (X₀ ↘ Spec (CommRingCat.of k₀))] :
    (∀ M : DerivedCategory (ProEtaleWeilSheaf k₀ ℓ X₀),
      WeilComplex.objectProperty k₀ ℓ X₀ M ↔
        ProEtale.constantModelBoundedConstructible (Profinite.padicAlgClRingObj ℓ)
          (X₀ ↘ Spec (CommRingCat.of k₀)).geometricFiber
          ((nativeGeometricForget k₀ ℓ X₀).obj M)) ∧
    (∀ (M : DerivedCategory (ProEtaleWeilSheaf k₀ ℓ X₀)) (a b : ℤ),
      (∀ n : ℤ, n < a ∨ b < n →
        IsZero ((DerivedCategory.homologyFunctor _ n).obj M)) ↔
      ∀ n : ℤ, n < a ∨ b < n →
        IsZero ((DerivedCategory.homologyFunctor _ n).obj
          ((nativeGeometricForget k₀ ℓ X₀).obj M))) ∧
    (∀ K L : WeilComplex k₀ ℓ X₀,
      DerivedCategory.finiteTorAmplitude _ ((nativeGeometricForget k₀ ℓ X₀).obj K.obj) ∧
      DerivedCategory.finiteTorAmplitude _ ((nativeGeometricForget k₀ ℓ X₀).obj L.obj) ∧
      (ProEtale.constantModelBoundedConstructible (Profinite.padicAlgClRingObj ℓ)
          (X₀ ↘ Spec (CommRingCat.of k₀)).geometricFiber ⊓
        DerivedCategory.finiteTorAmplitude _)
        (((ProEtale.CondensedRing.derivedHom (Profinite.padicAlgClRingObj ℓ)
          (X₀ ↘ Spec (CommRingCat.of k₀)).geometricFiber).obj
          (op ((nativeGeometricForget k₀ ℓ X₀).obj K.obj))).obj
          ((nativeGeometricForget k₀ ℓ X₀).obj L.obj))) := by
  let X := (X₀ ↘ Spec (CommRingCat.of k₀)).geometricFiber
  let aX := (X₀ ↘ Spec (CommRingCat.of k₀)).geometricFiberToAlgebraicClosure
  let : X.Over (Spec (CommRingCat.of (AlgebraicClosure k₀))) := ⟨aX⟩
  have : LocallyOfFiniteType aX := inferInstance
  have : QuasiCompact aX := inferInstance
  have : IsSeparated aX :=
    inferInstanceAs (IsSeparated (pullback.snd _ _))
  have : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian aX
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace aX }
  have : IsSeparated (X ↘ Spec (CommRingCat.of (AlgebraicClosure k₀))) := by
    change IsSeparated aX
    infer_instance
  have : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of (AlgebraicClosure k₀))) := by
    change LocallyOfFiniteType aX
    infer_instance
  have : QuasiCompact (X ↘ Spec (CommRingCat.of (AlgebraicClosure k₀))) := by
    change QuasiCompact aX
    infer_instance
  let Λ := Profinite.padicAlgClRingObj.{u} ℓ
  let F := ProEtale.AdicSheaf.forgetAb ℓ X ⋙
    Mod.comap (ProEtale.nativeModuleCoefficientIso ℓ X).hom
  let U := Endofunctor.IsoAlgebra.forget (WeilSheaf.frobeniusPullback k₀ ℓ X₀)
  obtain ⟨E, hE, _, _, _, _, hCons, _⟩ :=
    ProEtale.nativeModuleConstructibilityComparison k₀ (AlgebraicClosure k₀) ℓ
      (Ne.symm (Fact.out : ringChar k₀ ≠ ℓ)) X
  rw [hE] at hCons
  have : (F ⋙ (ProEtale.nativeOrdinaryPresentation ℓ X).functor).Faithful := by
    change (ProEtale.nativeToOrdinaryModules ℓ X).Faithful
    rw [← hE]
    infer_instance
  have : F.Faithful := Functor.Faithful.of_comp F
    (ProEtale.nativeOrdinaryPresentation ℓ X).functor
  let H := U ⋙ F
  let e := (U.mapDerivedCategoryCompIso F).symm
  have hPred := ProEtale.adicConstructibilityPredicateComparison ℓ X Λ
    (.algebraicClosure)
  have hIso : ∀ {M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (ProEtale.condensedRingObj Λ X)}, (M ≅ N) →
      (ProEtale.IsConstantModelConstructible Λ X M ↔
        ProEtale.IsConstantModelConstructible Λ X N) := by
    intro M N i
    rw [← hPred.1 M, ← hPred.1 N]
    exact ⟨fun h ↦ _root_.constructible_of_iso i h,
      fun h ↦ _root_.constructible_of_iso i.symm h⟩
  have hF : ∀ M, ProEtale.IsAdicConstructibleSheaf M ↔
      ProEtale.IsConstantModelConstructible Λ X (F.obj M) := by
    intro M
    exact (hCons M).trans (hIso
      ((ProEtale.nativeOrdinaryPresentation ℓ X).unitIso.symm.app (F.obj M)))
  have hHom (M : DerivedCategory (ProEtaleWeilSheaf k₀ ℓ X₀)) (n : ℤ) :
      H.obj ((DerivedCategory.homologyFunctor _ n).obj M) ≅
        (DerivedCategory.homologyFunctor _ n).obj
          ((nativeGeometricForget k₀ ℓ X₀).obj M) :=
    (H.mapDerivedCategoryHomologyFunctorIso n).app M ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso (e.app M)
  have hBound (M : DerivedCategory (ProEtaleWeilSheaf k₀ ℓ X₀)) :
      DerivedCategory.TStructure.t.bounded M ↔
        DerivedCategory.TStructure.t.bounded
          ((nativeGeometricForget k₀ ℓ X₀).obj M) := by
    constructor
    · intro h
      exact DerivedCategory.TStructure.t.bounded.prop_of_iso (e.app M)
        (H.bounded_mapDerivedCategory_obj h)
    · intro h
      exact H.bounded_of_bounded_mapDerivedCategory_obj
        (DerivedCategory.TStructure.t.bounded.prop_of_iso (e.symm.app M) h)
  have hCriterion : ∀ M : DerivedCategory (ProEtaleWeilSheaf k₀ ℓ X₀),
      WeilComplex.objectProperty k₀ ℓ X₀ M ↔
        ProEtale.constantModelBoundedConstructible Λ X
          ((nativeGeometricForget k₀ ℓ X₀).obj M) := by
    intro M
    change (_ ∧ ∀ n : ℤ, ProEtale.IsAdicConstructibleSheaf
      (U.obj ((DerivedCategory.homologyFunctor _ n).obj M))) ↔ (_ ∧ _)
    exact and_congr (hBound M) (forall_congr' fun n ↦
      (hF _).trans (hIso (hHom M n)))
  refine ⟨hCriterion, ?_, ?_⟩
  · intro M a b
    constructor
    · intro h n hn
      exact (H.map_isZero (h n hn)).of_iso (hHom M n).symm
    · intro h n hn
      have hz := (h n hn).of_iso (hHom M n)
      rw [IsZero.iff_id_eq_zero] at hz ⊢
      exact H.map_injective (by simpa using hz)
  · have : Fact (ringChar (AlgebraicClosure k₀)).Prime :=
      ⟨by rw [← Algebra.ringChar_eq k₀ (AlgebraicClosure k₀)]
          exact CharP.prime_ringChar k₀⟩
    have : Fact (ringChar (AlgebraicClosure k₀) ≠ ℓ) :=
      ⟨by rw [← Algebra.ringChar_eq k₀ (AlgebraicClosure k₀)]
          exact Fact.out⟩
    have : CharP (AlgebraicClosure k₀) (ringChar (AlgebraicClosure k₀)) :=
      ringChar.charP _
    have hHeart := ProEtale.coefficientHeart ℓ (Profinite.padicAlgClCondensedRing ℓ)
      (Or.inr rfl) (AlgebraicClosure k₀) (ringChar (AlgebraicClosure k₀))
      (Fact.out : ringChar (AlgebraicClosure k₀) ≠ ℓ) X
    have hTor : ∀ M, ProEtale.constantModelBoundedConstructible Λ X M →
        DerivedCategory.finiteTorAmplitude _ M := by
      intro M hM
      have hm : (ProEtale.constantModelBoundedConstructible Λ X ⊓
          DerivedCategory.finiteTorAmplitude _) M := by
        rw [hHeart.1]
        exact hM
      exact hm.2
    let Y : Over (Spec (CommRingCat.of (AlgebraicClosure k₀))) := Over.mk aX
    have : LocallyOfFiniteType Y.hom := by change LocallyOfFiniteType aX; infer_instance
    have : QuasiCompact Y.hom := by change QuasiCompact aX; infer_instance
    have : IsSeparated Y.hom := by change IsSeparated aX; infer_instance
    have : (ProEtale.boundedConstructible (ProEtale.condensedRingObj Λ X)).IsMonoidalClosed :=
      ProEtale.CondensedRing.isMonoidalClosed_boundedConstructible ℓ Y
    intro K L
    have hK := (hCriterion K.obj).mp K.property
    have hL := (hCriterion L.obj).mp L.property
    have hR : ProEtale.constantModelBoundedConstructible Λ X
        (((ProEtale.CondensedRing.derivedHom Λ X).obj
          (op ((nativeGeometricForget k₀ ℓ X₀).obj K.obj))).obj
          ((nativeGeometricForget k₀ ℓ X₀).obj L.obj)) := by
      rw [← hPred.2] at hK hL ⊢
      exact (ProEtale.boundedConstructible (ProEtale.condensedRingObj Λ X)).prop_ihom hK hL
    exact ⟨hTor _ hK, hTor _ hL, hR, hTor _ hR⟩

end AlgebraicGeometry.ProEtaleWeilSheaf
