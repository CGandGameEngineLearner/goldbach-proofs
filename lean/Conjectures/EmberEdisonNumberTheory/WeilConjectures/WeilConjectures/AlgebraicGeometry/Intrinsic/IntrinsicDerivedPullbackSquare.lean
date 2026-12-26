/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicConjugateComparisonTransport
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sf.SfOpenExceptionalBaseChange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.OpenTensorNormalization.ExactDerivedAdjunctionSupplement
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicConjugateComparisonTransport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Exact.ExactLocalizationInverseMate

/-!
# The intrinsic derived pullback square and the finite adjunctions

For a morphism `g : T ⟶ S` of schemes and a finite ring `A`, the exact pro-étale inverse image
on fixed-scalar sheaves and the finite intrinsic pullback are related by the square
`sfIntrinsicDerivedPullbackSquare A g` through the intrinsic realization equivalences. Its mates
for the finite adjunctions are the intrinsic comparisons of the right and left adjoints.

## Main definitions

* `AlgebraicGeometry.Scheme.sfIntrinsicDerivedPullbackSquare`: the square
  `D(g^*) ⋙ ι_T ≅ ι_S ⋙ D(g^*)ⁱⁿᵗ` of derived inverse images.

## Main statements

* `AlgebraicGeometry.Scheme.sfIntrinsicDerivedDirectImageComparison_mate`: the mate of the inverse
  of the square, for the derived direct-image adjunctions, is the inverse of the intrinsic
  derived direct-image comparison.
* `AlgebraicGeometry.Scheme.sfIntrinsicOpenExtensionComparison_mate`: for an open immersion, the
  inverse mate of the underived square, for the open adjunctions, is the intrinsic open-extension
  comparison.
* `AlgebraicGeometry.Scheme.sfIntrinsicDerivedOpenComparison_mate`: for an open immersion, the
  mate of the intrinsic open-extension comparison, for the derived open adjunctions, is the
  square.

## Implementation details

The derived open statement follows from the underived one by `exact_localization_inverse_mate`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
universe u

open CategoryTheory AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.Scheme

/-- The derived inverse image on fixed-scalar sheaves and the finite intrinsic derived pullback
agree through the intrinsic realization equivalences. -/
def sfIntrinsicDerivedPullbackSquare (A : Type u) [CommRing A] [Finite A] {T S : Scheme.{u}}
    (g : T ⟶ S) :
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) g).mapDerivedCategory ⋙
        (sfIntrinsicDerivedEquivalence T A).functor ≅
      (sfIntrinsicDerivedEquivalence S A).functor ⋙ sfIntrinsicDerivedPullback A g :=
  Functor.mapDerivedCategorySquareIso ((sfIntrinsicModuleEquivalence S A).funInvIdAssoc
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) g ⋙
      (sfIntrinsicModuleEquivalence T A).functor)).symm

/-- The mate of the inverse of `sfIntrinsicDerivedPullbackSquare`, for the fixed-scalar and the
intrinsic derived direct-image adjunctions, is the inverse of the intrinsic derived direct-image
comparison. -/
theorem sfIntrinsicDerivedDirectImageComparison_mate (A : Type u) [CommRing A] [Finite A]
    {T S : Scheme.{u}} (g : T ⟶ S) :
    mateEquiv
        (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A))
          g).mapDerivedCategoryRightDerivedAdjunction
        (sfIntrinsicConstantModuleAdjunction g A).mapDerivedCategoryRightDerivedAdjunction
        (TwoSquare.mk _ _ _ _ (sfIntrinsicDerivedPullbackSquare A g).inv) =
      (sfIntrinsicDerivedDirectImageComparison g A).inv :=
  derived_realization_mate A g

/-- For an open immersion `j`, the inverse mate of the square
`j^* ⋙ ι_U ≅ ι_T ⋙ ι_T⁻¹ ⋙ j^* ⋙ ι_U`, for the fixed-scalar and the intrinsic open adjunctions, is
the intrinsic open-extension comparison. -/
theorem sfIntrinsicOpenExtensionComparison_mate (A : Type u) [CommRing A] [Finite A]
    {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] :
    (mateEquiv
      (openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) j)
      (sfIntrinsicOpenAdjunction A j)).symm
      (TwoSquare.mk _ _ _ _ ((sfIntrinsicModuleEquivalence T A).funInvIdAssoc
        (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) j ⋙
          (sfIntrinsicModuleEquivalence U A).functor)).inv) =
    TwoSquare.mk _ _ _ _ (sfIntrinsicOpenExtensionComparison A j).hom := by
  rw [Equiv.symm_apply_eq]
  refine NatTrans.ext (funext fun X ↦ ?_)
  simp only [mateEquiv, Equiv.coe_fn_mk]
  simp only [Functor.comp_obj, sfIntrinsicPullback, sfIntrinsicTransport,
    Equivalence.funInvIdAssoc_inv_app, Functor.id_obj, Functor.comp_map, sfIntrinsicExtensionByZero,
    sfIntrinsicOpenAdjunction, Equivalence.symm_functor, Equivalence.symm_inverse,
    sfIntrinsicOpenExtensionComparison, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_comp, Functor.whiskerRight_twice, Category.assoc, Functor.whiskerLeft_comp,
    NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
    Adjunction.comp_unit_app, Equivalence.toAdjunction_unit, Equivalence.symm_unit,
    Equivalence.counitInv_app_functor,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    CategoryTheory.Functor.map_id, Equivalence.inv_fun_map, Functor.map_comp,
    Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp, cancelIso]
  let EU := U.sfIntrinsicModuleEquivalence A
  let adj := openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) j
  let Y := (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) j).obj X
  have h₁ : EU.unit.app Y ≫ adj.unit.app (EU.inverse.obj (EU.functor.obj Y)) ≫
      (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) j).map
        ((openImmersionLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1} A)) j).map
          (EU.unitIso.inv.app Y)) = adj.unit.app Y := by
    have hn := adj.unit.naturality (EU.unitIso.inv.app Y)
    dsimp only [Functor.id_map, Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hn
    rw [← hn]
    simp [EU]
  have key : EU.unit.app Y ≫ adj.unit.app (EU.inverse.obj (EU.functor.obj Y)) ≫
      (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) j).map
        ((openImmersionLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1} A)) j).map
          (EU.unitIso.inv.app Y)) ≫
      (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) j).map (adj.counit.app X) ≫
      (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) j).map
        ((T.sfIntrinsicModuleEquivalence A).unit.app X) =
      (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) j).map
        ((T.sfIntrinsicModuleEquivalence A).unit.app X) := by
    rw [reassoc_of% h₁, adj.right_triangle_components_assoc]
  conv_lhs => rw [← key]
  simp only [Functor.map_comp]
  rfl

/-- For an open immersion `j`, the mate of the intrinsic open-extension comparison, for the
fixed-scalar and the intrinsic derived open adjunctions, is `sfIntrinsicDerivedPullbackSquare`. -/
theorem sfIntrinsicDerivedOpenComparison_mate (A : Type u) [CommRing A] [Finite A]
    {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] :
    mateEquiv (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
        (openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) j))
      (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
        (sfIntrinsicOpenAdjunction A j))
      (Functor.mapDerivedCategorySquareIso (sfIntrinsicOpenExtensionComparison A j)).hom =
    (sfIntrinsicDerivedPullbackSquare A j).hom := by
  let a₁ := openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) j
  let a₂ := sfIntrinsicOpenAdjunction A j
  let τ := ((T.sfIntrinsicModuleEquivalence A).funInvIdAssoc
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) j ⋙
      (U.sfIntrinsicModuleEquivalence A).functor)).symm
  have hm : (mateEquiv a₁ a₂).symm (TwoSquare.mk _ _ _ _ τ.hom) =
      TwoSquare.mk _ _ _ _ (sfIntrinsicOpenExtensionComparison A j).hom :=
    sfIntrinsicOpenExtensionComparison_mate A j
  have : IsIso ((mateEquiv a₁ a₂).symm (TwoSquare.mk _ _ _ _ τ.hom)) := by
    rw [hm]
    exact inferInstanceAs (IsIso (sfIntrinsicOpenExtensionComparison A j).hom)
  obtain ⟨-, h, -, -⟩ := exact_localization_inverse_mate a₁ a₂ τ
  have he : asIso ((mateEquiv a₁ a₂).symm (TwoSquare.mk _ _ _ _ τ.hom)) =
      sfIntrinsicOpenExtensionComparison A j := Iso.ext hm
  rw [he] at h
  change (mateEquiv (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction a₁)
      (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction a₂)).symm
      (Functor.mapDerivedCategorySquareIso τ).hom =
    (Functor.mapDerivedCategorySquareIso (sfIntrinsicOpenExtensionComparison A j)).hom at h
  rw [← h]
  exact Equiv.apply_symm_apply _ _

end AlgebraicGeometry.Scheme
