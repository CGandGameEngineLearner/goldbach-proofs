/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.MateCoprojection
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ProjectionPasting
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.GeometricFiber.LowerShriek
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.GeometricFiber.OpenProjection
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.GeometricFiber.ProperProjection
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.PurityTensorMap
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.PurityTensorMapShift
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Native.NativeCompactProjectionFormula
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.UpperShriek
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.UpperShriekGeometric

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Tactic.ExactModProofs

/-!
# The co-projection map of the exceptional inverse image of Weil complexes

For a separated morphism of finite type `f : X ⟶ Y` of separated `k₀`-schemes of finite type
and a Weil complex `L` on `Y`, the co-projection map
`f^* L ⊗ Rf^! ℚ̄_ℓ ⟶ Rf^! L` of Weil complexes is natural in `L` and lies over the geometric
co-projection map `f̄^* L̄ ⊗ Rf̄^! ℚ̄_ℓ ⟶ Rf̄^! L̄`
(`AlgebraicGeometry.ProEtale.CondensedRing.upperShriekUnitTensorMap`) on the geometric fibres
(`AlgebraicGeometry.WeilComplex.exists_coprojection_forget_eq_upperShriekUnitTensorMap`).
The tensor product is the native derived tensor product of Weil complexes
(`AlgebraicGeometry.WeilComplex.nativeConstructibleTensor`).

## Construction

The map is the adjoint under `Rf₀! ⊣ Rf^!` of
`Rf₀!(f^* L ⊗ Rf^! ℚ̄_ℓ) ≅ Rf₀!(Rf^! ℚ̄_ℓ ⊗ f^* L) ≅ Rf₀! Rf^! ℚ̄_ℓ ⊗ L ⟶ ℚ̄_ℓ ⊗ L ≅ L`, built
from the symmetry of the native tensor product, a projection formula for `Rf₀!` and the counit.
Forgetting the Weil structure
(`AlgebraicGeometry.WeilComplex.geometricFiberBoundedConstructibleFunctor`) carries it to the
geometric map by a formal argument on adjunctions
(`CategoryTheory.Adjunction.exists_natTrans_map_comp_eq_homEquiv_coprojection`). The input is a
natural isomorphism `Rf̄_! ∘ For ≅ For ∘ Rf₀!` whose mate `For ∘ Rf^! ⟶ Rf̄^! ∘ For` is invertible
and which carries a projection formula for Weil complexes to the geometric projection formula.

This input
(`AlgebraicGeometry.WeilComplex.geometricFiberBoundedConstructibleFunctorLowerShriekIso`,
`WeilComplex.isIso_mateEquiv_geometricFiberBoundedConstructibleFunctorLowerShriekIso_app`,
`AlgebraicGeometry.WeilComplex.forgetProjectionCompat_nativeCompactProjectionIso`) is pasted from
the compactification `Rf₀! = Rg_* ∘ i_!` defining `Rf₀!`
(`CategoryTheory.Functor.map_projectionIsoOfComp_hom_app_of_iso`,
`CategoryTheory.Functor.isIso_mateEquiv_forgetCompIsoOfComp_app`): the comparisons for the open
immersion `i` (`AlgebraicGeometry.WeilComplex.forgetProjectionCompat_extensionByZero`) and for
the proper `g` (`AlgebraicGeometry.WeilComplex.forgetProjectionCompat_derivedLowerStar`), and the
identification of `ī_! ⋙ Rḡ_*` with `Rf̄_!` together with its projection morphisms
(`AlgebraicGeometry.WeilComplex.projectionMorphismIsoCompat_geometricFiberLowerShriekIso`).

## Implementation details

The comparisons are named definitions and the compatibilities are stated through the predicates
`CategoryTheory.Functor.ForgetProjectionCompat` and
`CategoryTheory.Functor.ProjectionMorphismIsoCompat`: the geometric fibres occur with two
definitionally equal but syntactically different ring structures on `k̄₀`, and comparing the
unfolded statements is expensive.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.WeilComplex

open ProEtale

attribute [local instance] CondensedRing.boundedConstructibleBraiding

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

section Native

variable (k₀ l) (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (X ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]

/-- The native tensor product of Weil complexes is symmetric. -/
theorem nonempty_nativeConstructibleTensor_iso_swap :
    Nonempty (nativeConstructibleTensor k₀ l X ≅
      CategoryTheory.Prod.swap _ _ ⋙ nativeConstructibleTensor k₀ l X) := by
  let := (ProEtaleWeilSheaf.nativeDerivedClosedComparison k₀ l X).weilClosed.monoidal
  let := (ProEtaleWeilSheaf.nativeDerivedClosedComparison k₀ l X).weilSymmetry
  exact ⟨NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (β_ A.1.obj A.2.obj))
    (fun {A B} g ↦ ObjectProperty.hom_ext _ (BraidedCategory.braiding_naturality g.1.hom g.2.hom))⟩

/-- The constant Weil complex `ℚ̄_ℓ` is a left unit for the native tensor product of Weil
complexes. -/
theorem nonempty_nativeConstructibleTensor_adicConstant_iso :
    Nonempty (CategoryTheory.Prod.sectR (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k₀ l X))
      _ ⋙ nativeConstructibleTensor k₀ l X ≅ 𝟭 _) := by
  let := (ProEtaleWeilSheaf.nativeDerivedClosedComparison k₀ l X).weilClosed.monoidal
  exact ⟨NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _
    (whiskerRightIso (ProEtaleWeilSheaf.nativeDerivedClosedComparison k₀ l X).weilUnit.symm A.obj ≪≫
      λ_ A.obj))
    (fun {A B} g ↦ ObjectProperty.hom_ext _ (by
      change (𝟙 _ ⊗ₘ g.hom) ≫
          ((ProEtaleWeilSheaf.nativeDerivedClosedComparison k₀ l X).weilUnit.inv ▷ B.obj ≫
            (λ_ B.obj).hom) =
        ((ProEtaleWeilSheaf.nativeDerivedClosedComparison k₀ l X).weilUnit.inv ▷ A.obj ≫
          (λ_ A.obj).hom) ≫ g.hom
      rw [id_tensorHom, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]))⟩

open scoped CategoryTheory.Obj in
/-- The underlying bounded constructible complex of the constant Weil complex `ℚ̄_ℓ` is the
unit `ℚ̄_ℓ` on the geometric fibre. -/
noncomputable def geometricFiberBoundedConstructibleFunctorObjAdicConstantIso :
    (geometricFiberBoundedConstructibleFunctor k₀ l X).obj
        (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k₀ l X)) ≅ 𝟙_ _ :=
  ObjectProperty.isoMk _
    ((adicSheafDerivedEquivCondensedMod l _).functor.mapIso
        (((Endofunctor.IsoAlgebra.forget _).mapDerivedCategorySingleFunctor 0).app _) ≪≫
      ((adicSheafEquivCondensedMod l _).functor.mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (_root_.DerivedCategory.singleFunctor _ 0).mapIso (adicSheafEquivCondensedModUnitIso l _) ≪≫
      _root_.DerivedCategory.singleFunctorObjUnitIso _)

end Native
section Coprojection

attribute [local instance] Compactification.over

variable {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))] [Y.Over (Spec (CommRingCat.of k₀))]
  [IsSeparated (Y ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))]
  [IsSeparated (X ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
  (f : X ⟶ Y) [f.IsOver (Spec (CommRingCat.of k₀))]
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

/-- The open part of the chosen compactification is an open immersion. -/
instance : IsOpenImmersion (nativeProjectionCompactification k₀ f).i :=
  (nativeProjectionCompactification k₀ f).isOpenImmersion

/-- The proper part of the chosen compactification is proper. -/
instance : IsProper (nativeProjectionCompactification k₀ f).g :=
  (nativeProjectionCompactification k₀ f).isProper

/-- The open part of the chosen compactification is quasi-compact. -/
instance : QuasiCompact (nativeProjectionCompactification k₀ f).i := by
  have : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (CommRingCat.of k₀))
  have : IsLocallyNoetherian (nativeProjectionCompactification k₀ f).Z :=
    LocallyOfFiniteType.isLocallyNoetherian (nativeProjectionCompactification k₀ f).g
  have : CompactSpace Y :=
    QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (CommRingCat.of k₀))
  have : CompactSpace (nativeProjectionCompactification k₀ f).Z :=
    QuasiCompact.compactSpace_of_compactSpace (nativeProjectionCompactification k₀ f).g
  have : IsNoetherian (nativeProjectionCompactification k₀ f).Z := ⟨⟩
  infer_instance

variable (k₀ l) in
/-- The direct image with compact support of Weil complexes is the extension by zero followed by
the proper direct image, for the chosen compactification `f = g ∘ i`. -/
noncomputable def derivedLowerShriekIsoCompactification :
    derivedLowerShriek k₀ l f ≅ extensionByZero (nativeProjectionCompactification k₀ f).i ⋙
      derivedLowerStar (nativeProjectionCompactification k₀ f).g :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

variable (k₀ l) in
/-- The pullback along `f` is the pullback along `g` followed by the pullback along `i`, for the
chosen compactification `f = g ∘ i`. -/
noncomputable def upperStarCompIsoCompactification :
    upperStar (nativeProjectionCompactification k₀ f).g ⋙
        upperStar (nativeProjectionCompactification k₀ f).i ≅
      upperStar (k₀ := k₀) (l := l) f :=
  (upperStarCompIso _ _).symm ≪≫ upperStarCongrIso (nativeProjectionCompactification k₀ f).comm.symm

variable (k₀ l) in
/-- **Forgetting the Weil structure commutes with `Rf₀!`**: `Rf̄_! ∘ For ≅ For ∘ Rf₀!`, pasted
from the comparisons for the extension by zero and the proper direct image of the chosen
compactification, and the identification `ī_! ⋙ Rḡ_* ≅ Rf̄_!`. -/
noncomputable abbrev geometricFiberBoundedConstructibleFunctorLowerShriekIso :
    geometricFiberBoundedConstructibleFunctor k₀ l X ⋙
        CondensedRing.boundedConstructibleLowerShriek l (geometricFiberHom (k₀ := k₀) f) ≅
      derivedLowerShriek k₀ l f ⋙ geometricFiberBoundedConstructibleFunctor k₀ l Y :=
  Functor.isoWhiskerLeft _ (geometricFiberLowerShriekIso k₀ l f).symm ≪≫
    Functor.forgetCompIsoOfComp (derivedLowerShriekIsoCompactification k₀ l f)
      (asIso (extensionByZeroForgetHom k₀ l (nativeProjectionCompactification k₀ f).i))
      (geometricFiberBoundedConstructibleFunctorLowerStarIso
        (nativeProjectionCompactification k₀ f).g)

variable (k₀ l) in
/-- Forgetting the Weil structure commutes with the pullback along `f`: `For ∘ f^* ≅ f̄^* ∘ For`,
pasted from the comparisons for `i` and `g`. -/
noncomputable abbrev geometricFiberBoundedConstructibleFunctorUpperStarIsoOfComp :
    upperStar f ⋙ geometricFiberBoundedConstructibleFunctor k₀ l X ≅
      geometricFiberBoundedConstructibleFunctor k₀ l Y ⋙
        CondensedRing.boundedConstructibleUpperStar _ l (geometricFiberHom (k₀ := k₀) f) :=
  Functor.forgetPullIsoOfComp (upperStarCompIsoCompactification k₀ l f)
    (upperStarForgetIso k₀ l (nativeProjectionCompactification k₀ f).i)
    (geometricFiberBoundedConstructibleFunctorUpperStarIso
      (nativeProjectionCompactification k₀ f).g)
    (geometricFiberUpperStarCompIso k₀ l f)

variable (k₀ l) in
/-- The projection formula `Rf₀! M ⊗ T ≅ Rf₀!(M ⊗ f^* T)` of Weil complexes, pasted from the
projection formulas of the extension by zero and of the proper direct image of the chosen
compactification. -/
noncomputable abbrev nativeCompactProjectionIso :
    nativeCompactProjectionLeft k₀ l f ≅ nativeCompactProjectionRight k₀ l f :=
  Functor.projectionIsoOfComp (derivedLowerShriekIsoCompactification k₀ l f)
    (upperStarCompIsoCompactification k₀ l f)
    ((extensionByZeroUpperStarAdjunction (k₀ := k₀) (l := l)
      (nativeProjectionCompactification k₀ f).i).bifunctorProjectionIso
        (upperStarTensorComparison k₀ l (nativeProjectionCompactification k₀ f).i))
    (derivedLowerStarNativeConstructibleTensorIso (nativeProjectionCompactification k₀ f).g)

/-- The mate `For ∘ Rf^! ⟶ Rf̄^! ∘ For` of the comparison
`AlgebraicGeometry.WeilComplex.geometricFiberBoundedConstructibleFunctorLowerShriekIso` under
`Rf₀! ⊣ Rf^!` and `Rf̄_! ⊣ Rf̄^!` is invertible. -/
theorem isIso_mateEquiv_geometricFiberBoundedConstructibleFunctorLowerShriekIso_app
    [HasUpperShriek k₀ l f] (L : WeilComplex k₀ l Y) :
    IsIso ((mateEquiv (derivedLowerShriekUpperShriekAdjunction f)
      (CondensedRing.boundedConstructibleUpperShriekAdjunction l (geometricFiberHom (k₀ := k₀) f))
      (TwoSquare.mk _ _ _ _
        (geometricFiberBoundedConstructibleFunctorLowerShriekIso k₀ l f).hom)).app L) := by
  let c := nativeProjectionCompactification k₀ f
  have := isLeftAdjoint_derivedLowerStar_of_isProper (k₀ := k₀) (l := l) c.g
  let θ := geometricFiberLowerShriekIso k₀ l f
  let ℓ := derivedLowerShriekIsoCompactification k₀ l f
  let βI := asIso (extensionByZeroForgetHom k₀ l c.i)
  let βG := geometricFiberBoundedConstructibleFunctorLowerStarIso (k₀ := k₀) (l := l) c.g
  have hβ : TwoSquare.mk _ _ _ _
      (geometricFiberBoundedConstructibleFunctorLowerShriekIso k₀ l f).hom =
      (TwoSquare.mk _ _ _ _ (Functor.forgetCompIsoOfComp ℓ βI βG).hom).whiskerRight θ.inv := by
    ext K
    rfl
  have hm := Functor.isIso_mateEquiv_forgetCompIsoOfComp_app ℓ βI βG
    (extensionByZeroUpperStarAdjunction c.i) (Adjunction.ofIsLeftAdjoint (derivedLowerStar c.g))
    (derivedLowerShriekUpperShriekAdjunction f)
    (CondensedRing.boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ l
      (geometricFiberHom (k₀ := k₀) c.i))
    (Adjunction.ofIsLeftAdjoint (CondensedRing.boundedConstructibleLowerStar l
      (geometricFiberHom (k₀ := k₀) c.g)))
    (isIso_mateEquiv_extensionByZeroForgetHom_app (k₀ := k₀) (l := l) c.i)
    (fun L ↦ isIso_mateEquiv_geometricFiberBoundedConstructibleFunctorLowerStarIso c.g _ _ L) L
  rw [hβ, mateEquiv_conjugateEquiv_vcomp _
    ((CondensedRing.boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction _ l
      (geometricFiberHom (k₀ := k₀) c.i)).comp
      (Adjunction.ofIsLeftAdjoint (CondensedRing.boundedConstructibleLowerStar l
        (geometricFiberHom (k₀ := k₀) c.g))))]
  dsimp only [TwoSquare.whiskerBottom]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  infer_instance

/-- **Forgetting the Weil structure carries the projection formula of Weil complexes to the
geometric projection formula**: the underlying morphism on the geometric fibres of
`AlgebraicGeometry.WeilComplex.nativeCompactProjectionIso` is the exceptional projection morphism
`Rf̄_! M̄ ⊗ T̄ ⟶ Rf̄_!(M̄ ⊗ f̄^* T̄)`, up to the comparisons of forgetting the Weil structure with
`Rf₀!`, `f^*` and the tensor products. -/
theorem forgetProjectionCompat_nativeCompactProjectionIso :
    Functor.ForgetProjectionCompat (nativeCompactProjectionIso k₀ l f)
      (geometricFiberBoundedConstructibleFunctorTensorIso k₀ l X)
      (geometricFiberBoundedConstructibleFunctorTensorIso k₀ l Y)
      (geometricFiberBoundedConstructibleFunctorLowerShriekIso k₀ l f)
      (geometricFiberBoundedConstructibleFunctorUpperStarIsoOfComp k₀ l f)
      (CondensedRing.boundedConstructibleExceptionalProjectionMorphism l
        (geometricFiberHom (k₀ := k₀) f)) :=
  Functor.map_projectionIsoOfComp_hom_app_of_iso _ _ _ _
    (geometricFiberBoundedConstructibleFunctorTensorIso k₀ l X)
    (geometricFiberBoundedConstructibleFunctorTensorIso k₀ l
      (nativeProjectionCompactification k₀ f).Z)
    (geometricFiberBoundedConstructibleFunctorTensorIso k₀ l Y) _ _ _ _
    (geometricFiberUpperStarCompIso k₀ l f) (geometricFiberLowerShriekIso k₀ l f) _
    (fun φ B ↦ (CondensedRing.boundedConstructibleUpperStarLowerStarAdjunction l
      (geometricFiberHom (k₀ := k₀)
        (nativeProjectionCompactification k₀ f).g)).projectionMorphism_natural_left φ B) _
    (fun K _ _ h ↦ (CondensedRing.boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction
      _ l (geometricFiberHom (k₀ := k₀)
        (nativeProjectionCompactification k₀ f).i)).inv_projectionComparison_natural_right K h)
    (forgetProjectionCompat_derivedLowerStar (nativeProjectionCompactification k₀ f).g)
    (forgetProjectionCompat_extensionByZero (nativeProjectionCompactification k₀ f).i) _
    (projectionMorphismIsoCompat_geometricFiberLowerShriekIso f)

/-- The co-projection map of Weil complexes lies over the geometric co-projection map, written as
the adjoint of `Rf̄_!(f̄^* L̄ ⊗ Rf̄^! ℚ̄_ℓ) ⟶ L̄`; a step of
`exists_coprojection_forget_eq_upperShriekUnitTensorMap`. -/
private theorem exists_coprojection_forget_eq_homEquiv [HasUpperShriek k₀ l f] :
    ∃ π : upperStar f ⋙ (𝟭 (WeilComplex k₀ l X)).prod' ((Functor.const _).obj
          ((upperShriek f).obj (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k₀ l Y)))) ⋙
          nativeConstructibleTensor k₀ l X ⟶
        upperShriek f,
      ∀ L : WeilComplex k₀ l Y,
        ∃ (φ : (geometricFiberBoundedConstructibleFunctor k₀ l X).obj ((upperShriek f).obj L) ≅
            (CondensedRing.boundedConstructibleUpperShriek l (geometricFiberHom (k₀ := k₀) f)).obj
              ((geometricFiberBoundedConstructibleFunctor k₀ l Y).obj L))
          (ψ : (geometricFiberBoundedConstructibleFunctor k₀ l X).obj
              ((upperStar f ⋙ (𝟭 (WeilComplex k₀ l X)).prod' ((Functor.const _).obj
                ((upperShriek f).obj (WeilSheaf.toComplex.obj
                  (WeilSheaf.adicConstant k₀ l Y)))) ⋙ nativeConstructibleTensor k₀ l X).obj L) ≅
            (CondensedRing.boundedConstructibleUpperStar _ l (geometricFiberHom (k₀ := k₀) f)).obj
                ((geometricFiberBoundedConstructibleFunctor k₀ l Y).obj L) ⊗
              (CondensedRing.boundedConstructibleUpperShriek l
                (geometricFiberHom (k₀ := k₀) f)).obj (𝟙_ _)),
          (geometricFiberBoundedConstructibleFunctor k₀ l X).map (π.app L) ≫ φ.hom =
            ψ.hom ≫ CondensedRing.upperShriekUnitTensorMap l (geometricFiberHom (k₀ := k₀) f)
              ((geometricFiberBoundedConstructibleFunctor k₀ l Y).obj L) := by
  exact Adjunction.exists_natTrans_map_comp_eq_homEquiv_coprojection
    (derivedLowerShriekUpperShriekAdjunction f)
    (CondensedRing.boundedConstructibleUpperShriekAdjunction l (geometricFiberHom (k₀ := k₀) f))
    (nativeConstructibleTensor k₀ l X) (nativeConstructibleTensor k₀ l Y) (upperStar f)
    (CondensedRing.boundedConstructibleUpperStar _ l (geometricFiberHom (k₀ := k₀) f))
    (geometricFiberBoundedConstructibleFunctorLowerShriekIso k₀ l f)
    (isIso_mateEquiv_geometricFiberBoundedConstructibleFunctorLowerShriekIso_app f)
    (geometricFiberBoundedConstructibleFunctorTensorIso k₀ l X)
    (geometricFiberBoundedConstructibleFunctorTensorIso k₀ l Y)
    (geometricFiberBoundedConstructibleFunctorUpperStarIsoOfComp k₀ l f)
    (nativeCompactProjectionIso k₀ l f)
    (fun M K ↦ ((CondensedRing.boundedConstructibleExceptionalProjection l
      (geometricFiberHom (k₀ := k₀) f)).app M).app K)
    (fun g K ↦ CondensedRing.boundedConstructibleExceptionalProjectionMorphism_natural_left l _ g K)
    (forgetProjectionCompat_nativeCompactProjectionIso f)
    (nonempty_nativeConstructibleTensor_iso_swap k₀ l X).some _
    (nonempty_nativeConstructibleTensor_adicConstant_iso k₀ l Y).some
    (geometricFiberBoundedConstructibleFunctorObjAdicConstantIso k₀ l Y)

end Coprojection

section CoprojectionMap

variable {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))] [Y.Over (Spec (CommRingCat.of k₀))]
  (f : X ⟶ Y) [f.IsOver (Spec (CommRingCat.of k₀))]
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))] [QuasiSeparated (Y ↘ Spec (CommRingCat.of k₀))]
  [IsSeparated (Y ↘ Spec (CommRingCat.of k₀))]
  [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [IsSeparated (X ↘ Spec (CommRingCat.of k₀))] [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))]
  [HasUpperShriek k₀ l f]

/-- **The co-projection map of Weil complexes lies over the geometric one**: for a separated
morphism of finite type `f : X ⟶ Y` of separated `k₀`-schemes of finite type, there is a morphism
of Weil complexes `f^* L ⊗ Rf^! ℚ̄_ℓ ⟶ Rf^! L`, natural in `L`, which on the geometric fibre `X̄`
is the geometric co-projection map `f̄^* L̄ ⊗ Rf̄^! ℚ̄_ℓ ⟶ Rf̄^! L̄`, up to isomorphisms `ψ_L` of
the sources and `φ_L` of the targets. -/
theorem exists_coprojection_forget_eq_upperShriekUnitTensorMap :
    ∃ π : upperStar f ⋙ (𝟭 (WeilComplex k₀ l X)).prod' ((Functor.const _).obj
          ((upperShriek f).obj (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k₀ l Y)))) ⋙
          nativeConstructibleTensor k₀ l X ⟶
        upperShriek f,
      ∀ L : WeilComplex k₀ l Y,
        ∃ (φ : (adicSheafDerivedEquivCondensedMod l
            (X ↘ Spec (CommRingCat.of k₀)).geometricFiber).functor.obj
              (forget.obj ((upperShriek f).obj L)) ≅
          ((CondensedRing.boundedConstructibleUpperShriek l (geometricFiberHom (k₀ := k₀) f)).obj
            (geometricFiberBoundedConstructibleObj L)).obj)
          (ψ : (adicSheafDerivedEquivCondensedMod l
            (X ↘ Spec (CommRingCat.of k₀)).geometricFiber).functor.obj
              (forget.obj ((upperStar f ⋙ (𝟭 (WeilComplex k₀ l X)).prod' ((Functor.const _).obj
                ((upperShriek f).obj (WeilSheaf.toComplex.obj
                  (WeilSheaf.adicConstant k₀ l Y)))) ⋙
                nativeConstructibleTensor k₀ l X).obj L)) ≅
          ((CondensedRing.boundedConstructibleUpperStar _ l (geometricFiberHom (k₀ := k₀) f)).obj
              (geometricFiberBoundedConstructibleObj L) ⊗
            (CondensedRing.boundedConstructibleUpperShriek l
              (geometricFiberHom (k₀ := k₀) f)).obj (𝟙_ _)).obj),
        (adicSheafDerivedEquivCondensedMod l _).functor.map (forget.map (π.app L)) ≫ φ.hom =
          ψ.hom ≫ (ObjectProperty.ι _).map (CondensedRing.upperShriekUnitTensorMap l
            (geometricFiberHom (k₀ := k₀) f) (geometricFiberBoundedConstructibleObj L)) := by
  obtain ⟨π, hπ⟩ := exists_coprojection_forget_eq_homEquiv (k₀ := k₀) (l := l) f
  refine ⟨π, fun L ↦ ?_⟩
  obtain ⟨φ, ψ, h⟩ := hπ L
  refine ⟨(ObjectProperty.ι _).mapIso φ, (ObjectProperty.ι _).mapIso ψ, ?_⟩
  have h' := congrArg (ObjectProperty.ι _).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact h'

end CoprojectionMap

end AlgebraicGeometry.WeilComplex
