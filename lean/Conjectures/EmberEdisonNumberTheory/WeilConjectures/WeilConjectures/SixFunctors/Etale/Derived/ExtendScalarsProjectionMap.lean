/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMateArrow
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalSquare
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeLowerStar
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeUpperShriek
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjection

/-!
# Derived extension of scalars and the étale projection maps

Let `φ : Λ →+* Λ'` be a morphism of commutative rings, not necessarily flat, and write
`Ψ = L(sheafExtendScalars φ -)` for the derived extension of scalars of étale sheaves. It is
strong monoidal through its tensor comparison `Ψ(K ⊗ᴸ M) ≅ Ψ K ⊗ᴸ Ψ M`
(`CategoryTheory.Functor.leftDerivedTensorComparison`), and for `g : Z ⟶ Y` it commutes with
the derived pullbacks, `Ψ ⋙ Lg^* ≅ Lg^* ⋙ Ψ`
(`AlgebraicGeometry.Etale.leftDerivedUpperStarEtaleSheafExtendScalarsIso`). We show that these
isomorphisms are compatible with the tensor comparisons of `Lg^*`: all of them are induced
through the counits of the left derived functors by the monoidal isomorphism
`g^*(Λ' ⊗_Λ -) ≅ Λ' ⊗_Λ g^*(-)`
(`CategoryTheory.Functor.map_leftDerivedTensorComparison_comp_eq_of_counit`, which does not
require `Ψ` to be exact).

The generic arrow isomorphism
`AlgebraicGeometry.Etale.arrowIsoMapRightDerivedLowerStarProjectionMap` turns such a
compatibility into an isomorphism of arrows between `N` of the projection map
`Rg_* M ⊗ᴸ L ⟶ Rg_*(M ⊗ᴸ Lg^* L)` and the projection map at `(N M, N L)`, when the base change
map of `Rg_*` is invertible.

## Main results

- `AlgebraicGeometry.Etale.comparisonCompatible_leftDerivedUpperStarEtaleSheafExtendScalarsIso`:
  the compatibility of `Ψ ⋙ Lg^* ≅ Lg^* ⋙ Ψ` with the tensor comparisons.
- `AlgebraicGeometry.Etale.arrowIsoMapRightDerivedLowerStarProjectionMap`: for functors `N`
  between derived categories of étale sheaves commuting with `Lg^*` compatibly with the tensor
  comparisons, `N` of the projection map of `Rg_*` is, as an arrow, the projection map.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u' u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

section General

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] [Etale.UpperStarPreservesFlat A]
  (B : Type u') [Category.{u + 1} B] [Abelian B] [IsGrothendieckAbelian.{u + 1} B]
  [MonoidalCategory B] [MonoidalPreadditive B] [SymmetricCategory B] [MonoidalClosed B]
  [Abelian.HasFunctorialFlatResolution B] [Etale.UpperStarPreservesFlat B]

section LowerStar

variable {Z Y : Scheme.{u}} (g : Z ⟶ Y)
  {N_Y : DerivedCategory (Sheaf Y.smallEtaleTopology A) ⥤
    DerivedCategory (Sheaf Y.smallEtaleTopology B)}
  {N_Z : DerivedCategory (Sheaf Z.smallEtaleTopology A) ⥤
    DerivedCategory (Sheaf Z.smallEtaleTopology B)}
  {α : N_Y ⋙ L((g)^*[B]) ≅ L((g)^*[A]) ⋙ N_Z}
  {m_Z : (Functor.postcompose₂.obj N_Z).obj (-⊗ᴸ-(Z)[A]) ≅
    (((Functor.whiskeringLeft₂ _).obj N_Z).obj N_Z).obj (-⊗ᴸ-(Z)[B])}
  {m_Y : (Functor.postcompose₂.obj N_Y).obj (-⊗ᴸ-(Y)[A]) ≅
    (((Functor.whiskeringLeft₂ _).obj N_Y).obj N_Y).obj (-⊗ᴸ-(Y)[B])}

/-- Let `N_Y`, `N_Z` be functors from complexes of étale sheaves with values in `A` to complexes
of étale sheaves with values in `B`, carrying tensor isomorphisms and commuting with the derived
pullbacks `Lg^*` through `α`, compatibly with the tensor comparisons. If the base change map
`N_Y (Rg_* M') ⟶ Rg_* (N_Z M')`, the mate of `α`, is an isomorphism at `M' = M` and at
`M' = M ⊗ᴸ Lg^* L`, then `N_Y` of the projection map `Rg_* M ⊗ᴸ L ⟶ Rg_*(M ⊗ᴸ Lg^* L)` is
isomorphic, as an arrow, to the projection map at `(N_Z M, N_Y L)`. -/
noncomputable def arrowIsoMapRightDerivedLowerStarProjectionMap
    (H : Adjunction.ComparisonCompatible α (leftDerivedUpperStarTensorComparison A g)
      (leftDerivedUpperStarTensorComparison B g) m_Z m_Y)
    (M : DerivedCategory (Sheaf Z.smallEtaleTopology A))
    (L : DerivedCategory (Sheaf Y.smallEtaleTopology A))
    [IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction A g)
      (derivedUpperStarLowerStarAdjunction B g) α.hom).app M)]
    [IsIso ((mateEquiv (derivedUpperStarLowerStarAdjunction A g)
      (derivedUpperStarLowerStarAdjunction B g) α.hom).app
        (((-⊗ᴸ-(Z)[A]).obj M).obj (L((g)^*[A]).obj L)))] :
    Arrow.mk (N_Y.map (((rightDerivedLowerStarProjectionMap A g).app M).app L)) ≅
      Arrow.mk (((rightDerivedLowerStarProjectionMap B g).app (N_Z.obj M)).app (N_Y.obj L)) :=
  Adjunction.arrowIsoRightAdjointProjectionMap (derivedUpperStarLowerStarAdjunction A g)
    (derivedUpperStarLowerStarAdjunction B g) H M L

end LowerStar

omit [Etale.UpperStarPreservesFlat A] in
/-- The tensor comparison of `Lg^*` is the general one of the exact monoidal functor `g^*`
(`AlgebraicGeometry.Etale.leftDerivedUpperStarTensorComparison_eq_leftDerivedTensorComparison`),
stated over a general coefficient category so that the kernel checks it there. -/
private lemma leftDerivedUpperStarTensorComparison_eq_leftDerivedTensorComparison'
    [Etale.UpperStarPreservesFlat A] {Z Y : Scheme.{u}} (g : Z ⟶ Y) :
    leftDerivedUpperStarTensorComparison A g = (upperStar A g).leftDerivedTensorComparison :=
  rfl

end General

-- Use the monoidal structure of the derived tensor product of étale sheaves, see
-- `WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory
-- Write the ring structure of the coefficient rings (for instance `Λ ⧸ (ϖ)ⁿ`) as the one underlying
-- their commutative ring structure, as in `WeilConjectures.SixFunctors.CoefficientReduction`.
attribute [local instance 2000] CommRing.toRing

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ')

section UpperStar

variable {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- The isomorphism `L(Λ' ⊗_Λ -) ⋙ Lg^* ≅ L((Λ' ⊗_Λ -) ⋙ g^*)` of functors
`D(Y_ét, Λ) ⥤ D(Z_ét, Λ')`: both are total left derived functors of `(Λ' ⊗_Λ -) ⋙ g^*`
(`AlgebraicGeometry.Etale.isLeftDerivedFunctor_leftDerivedEtaleSheafExtendScalarsUpperStar`). -/
noncomputable def leftDerivedEtaleSheafExtendScalarsUpperStarCompIso :
    L(sheafExtendScalars φ Y) ⋙ L((g)^*[ModuleCat.{u + 1} Λ']) ≅
      L(sheafExtendScalars φ Y ⋙ (g)^*[ModuleCat.{u + 1} Λ']) :=
  Functor.leftDerivedNatIso _ _ (leftDerivedEtaleSheafExtendScalarsUpperStarCounit φ g)
    (sheafExtendScalars φ Y ⋙ (g)^*[ModuleCat.{u + 1} Λ']).leftDerivedFunctorCounit
    (HomotopyCategory.quasiIso _ (.up ℤ))
    (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ))
      DerivedCategory.Qh)

/-- The isomorphism `L(Λ' ⊗_Λ -) ⋙ Lg^* ≅ L((Λ' ⊗_Λ -) ⋙ g^*)` is compatible with the
counits. -/
lemma leftDerivedEtaleSheafExtendScalarsUpperStarCompIso_hom_app_comp_counit
    (X : HomotopyCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (.up ℤ)) :
    (leftDerivedEtaleSheafExtendScalarsUpperStarCompIso φ g).hom.app (DerivedCategory.Qh.obj X) ≫
        (sheafExtendScalars φ Y ⋙ (g)^*[ModuleCat.{u + 1} Λ']).leftDerivedFunctorCounit.app X =
      L((g)^*[ModuleCat.{u + 1} Λ']).map ((sheafExtendScalars φ Y).leftDerivedFunctorCounit.app X) ≫
        (g)^*[ModuleCat.{u + 1} Λ'].leftDerivedFunctorCounit.app
          (((sheafExtendScalars φ Y).mapHomotopyCategory (.up ℤ)).obj X) ≫
        DerivedCategory.Qh.map ((Functor.mapHomotopyCategoryCompIso
          (Iso.refl (sheafExtendScalars φ Y ⋙ (g)^*[ModuleCat.{u + 1} Λ'])) (.up ℤ)).hom.app X) :=
  (Functor.leftDerivedNatTrans_app _ _ (leftDerivedEtaleSheafExtendScalarsUpperStarCounit φ g)
    (sheafExtendScalars φ Y ⋙ (g)^*[ModuleCat.{u + 1} Λ']).leftDerivedFunctorCounit
    (HomotopyCategory.quasiIso _ (.up ℤ)) _ X).trans (Category.assoc _ _ _)

/-- The inverse of the commutation `L(Λ' ⊗_Λ -) ⋙ Lg^* ≅ Lg^* ⋙ L(Λ' ⊗_Λ -)` is induced, through
the counits of the four left derived functors, by the inverse of the isomorphism
`g^*(Λ' ⊗_Λ F) ≅ Λ' ⊗_Λ g^* F` of `AlgebraicGeometry.Etale.sheafExtendScalarsCompUpperStarIso`. -/
lemma leftDerivedUpperStarEtaleSheafExtendScalarsIso_inv_app_comp_leftDerivedFunctorCounit
    (X : HomotopyCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (.up ℤ)) :
    (leftDerivedUpperStarEtaleSheafExtendScalarsIso φ g).inv.app (DerivedCategory.Qh.obj X) ≫
        L((g)^*[ModuleCat.{u + 1} Λ']).map
          ((sheafExtendScalars φ Y).leftDerivedFunctorCounit.app X) ≫
        (g)^*[ModuleCat.{u + 1} Λ'].leftDerivedFunctorCounit.app
          (((sheafExtendScalars φ Y).mapHomotopyCategory (.up ℤ)).obj X) =
      L(sheafExtendScalars φ Z).map ((g)^*[ModuleCat.{u + 1} Λ].leftDerivedFunctorCounit.app X) ≫
        (sheafExtendScalars φ Z).leftDerivedFunctorCounit.app
          (((g)^*[ModuleCat.{u + 1} Λ].mapHomotopyCategory (.up ℤ)).obj X) ≫
        DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory
          (sheafExtendScalarsCompUpperStarIso φ g).inv (.up ℤ)).app X) := by
  have hc := leftDerivedUpperStarEtaleSheafExtendScalarsIso_hom_app_comp_counit φ g X
  have hM : (mapHomotopyCategoryEtaleSheafExtendScalarsCompUpperStarIso φ g).hom.app X ≫
      (NatTrans.mapHomotopyCategory (sheafExtendScalarsCompUpperStarIso φ g).inv
        (.up ℤ)).app X = 𝟙 _ := by
    simp only [mapHomotopyCategoryEtaleSheafExtendScalarsCompUpperStarIso, Iso.trans_hom,
      Iso.symm_hom, NatTrans.comp_app, Functor.mapHomotopyCategoryCompIso_refl_hom_app,
      Functor.mapHomotopyCategoryCompIso_refl_inv_app, Category.id_comp, Category.comp_id]
    rw [← NatTrans.comp_app, ← NatTrans.mapHomotopyCategory_comp, Iso.hom_inv_id,
      NatTrans.mapHomotopyCategory_id]
    rfl
  have hM' : DerivedCategory.Qh.map
      ((mapHomotopyCategoryEtaleSheafExtendScalarsCompUpperStarIso φ g).hom.app X) ≫
        DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory
          (sheafExtendScalarsCompUpperStarIso φ g).inv (.up ℤ)).app X) = 𝟙 _ := by
    rw [← Functor.map_comp, hM, CategoryTheory.Functor.map_id]
  simp only [leftDerivedUpperStarEtaleSheafExtendScalarsCounit,
    leftDerivedEtaleSheafExtendScalarsUpperStarCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc] at hc
  rw [← cancel_epi ((leftDerivedUpperStarEtaleSheafExtendScalarsIso φ g).hom.app _),
    Iso.hom_inv_id_app_assoc, reassoc_of% hc, hM']
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

/-- **Extension of scalars commutes with `Lg^*` compatibly with the tensor comparisons.** The
commutation `Ψ ⋙ Lg^* ≅ Lg^* ⋙ Ψ` of the derived extension of scalars `Ψ` along `φ` with the
derived pullback along `g` is compatible with the tensor comparisons of `Lg^*` over `Λ` and
over `Λ'` and those of `Ψ`. The ring morphism `φ` need not be flat. -/
lemma comparisonCompatible_leftDerivedUpperStarEtaleSheafExtendScalarsIso :
    Adjunction.ComparisonCompatible (leftDerivedUpperStarEtaleSheafExtendScalarsIso φ g)
      (leftDerivedUpperStarTensorComparison _ g) (leftDerivedUpperStarTensorComparison _ g)
      (asIso (sheafExtendScalars φ Z).leftDerivedTensorComparison)
      (asIso (sheafExtendScalars φ Y).leftDerivedTensorComparison) :=
by
  rw [leftDerivedUpperStarTensorComparison_eq_leftDerivedTensorComparison',
    leftDerivedUpperStarTensorComparison_eq_leftDerivedTensorComparison']
  exact Functor.comparisonCompatible_leftDerivedTensorComparison_of_counit _ _ _ _
    (sheafExtendScalarsCompUpperStarIso φ g) (leftDerivedUpperStarEtaleSheafExtendScalarsIso φ g)
    (leftDerivedEtaleSheafExtendScalarsUpperStarCompIso φ g).hom
    (leftDerivedUpperStarEtaleSheafExtendScalarsIso_inv_app_comp_leftDerivedFunctorCounit φ g)
    (leftDerivedEtaleSheafExtendScalarsUpperStarCompIso_hom_app_comp_counit φ g)

end UpperStar

end AlgebraicGeometry.Etale
