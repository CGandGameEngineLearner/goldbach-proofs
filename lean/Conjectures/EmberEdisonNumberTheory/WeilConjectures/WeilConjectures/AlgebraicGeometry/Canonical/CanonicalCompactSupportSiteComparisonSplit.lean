/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Canonical.CanonicalCompactSupportSiteComparison

/-!
# The compact-support site comparison as an open and a proper comparison

The canonical compact-support site comparison `compactSupportSiteComparison A c` of a
compactification `c = (X ⟶[i] Z ⟶[g] Y)` is, on a bounded below object, the open-extension site
comparison `properOpenSiteExtensionIso A c.i` followed by the canonical direct-image mate of
`c.g`, written in the unbounded derived categories.

## Main definitions

* `AlgebraicGeometry.ProEtale.fixedComparisonDirectImageMateι`: the canonical derived
  direct-image mate `fixedComparisonDirectImageMatePlus` on bounded below objects, as a map in the
  unbounded derived categories.

## Main statements

* `AlgebraicGeometry.ProEtale.compactSupportSiteComparison_inv_app`: the inverse of the
  compact-support site comparison is the open comparison followed by the direct-image mate.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AlgebraicGeometry.ProEtale

/-- The canonical derived direct-image mate `fixedComparisonDirectImageMatePlus` on bounded below
objects, in the unbounded derived categories: `R(f_*)ᵉᵗ` followed by comparison pullback maps to
comparison pullback followed by `R(f_*)`. -/
def fixedComparisonDirectImageMateι (Λ : Type (u + 1)) [CommRing Λ]
    {U V : Scheme.{u}} (f : U ⟶ V) :
    DerivedCategory.Plus.ι ⋙ (Etale.lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctor ⋙
        (comparisonUpperStar (ModuleCat.{u + 1} Λ) V).mapDerivedCategory ⟶
      DerivedCategory.Plus.ι ⋙ (comparisonUpperStar (ModuleCat.{u + 1} Λ) U).mapDerivedCategory ⋙
        (lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctor :=
  Functor.whiskerRight
      (Etale.lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctorPlusCompatibility.inv
      (comparisonUpperStar (ModuleCat.{u + 1} Λ) V).mapDerivedCategory ≫
    Functor.whiskerRight (fixedComparisonDirectImageMatePlus Λ f) DerivedCategory.Plus.ι ≫
    Functor.whiskerLeft (comparisonUpperStar (ModuleCat.{u + 1} Λ) U).mapDerivedCategoryPlus
      (lowerStar (ModuleCat.{u + 1} Λ) f).rightDerivedFunctorPlusCompatibility.hom

/-- On a bounded below object `K`, the inverse of the compact-support site comparison is the
direct-image mate at `i_! K` followed by `Rg_*` of the open-extension site comparison at `K`. -/
theorem compactSupportSiteComparison_inv_app (A : Type (u + 1)) [CommRing A] [Finite A]
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A))) :
    ((compactSupportSiteComparison A c).app K).inv =
      (fixedComparisonDirectImageMateι A c.g).app
          ((Etale.openImmersionLowerShriek (ModuleCat.{u + 1} A) c.i).mapDerivedCategoryPlus.obj
            K) ≫
        (lowerStar (ModuleCat.{u + 1} A) c.g).rightDerivedFunctor.map
          (DerivedCategory.Plus.ι.map ((properOpenSiteExtensionIso A c.i).hom.app K)) := by
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, compactSupportSiteComparison,
    Functor.mapDerivedCategoryPlusCompatibility, Iso.refl_symm,
    rightDerivedLowerShriekOfCompactificationPlusCompatibility, Functor.isoWhiskerRight_refl,
    Iso.refl_trans, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
    Functor.isoWhiskerLeft_trans, compactSupportSiteComparisonPlus,
    Functor.isoWhiskerRight_trans, Functor.isoWhiskerLeft_refl,
    Etale.rightDerivedLowerShriekOfCompactificationPlusCompatibility, NatIso.trans_app,
    Iso.trans_inv, Iso.app_inv, Functor.associator_inv_app, Functor.isoWhiskerRight_inv,
    Functor.whiskerRight_app, CategoryTheory.Functor.map_id, Category.comp_id, Iso.symm_inv,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Category.id_comp, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.id_hom,
    Functor.isoWhiskerLeft_hom, asIso_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_twice, NatTrans.comp_app, Functor.comp_map, Category.assoc,
    Functor.whiskerLeft_twice, Iso.refl_inv, Functor.whiskerRight_id', NatTrans.id_app,
    fixedComparisonDirectImageMateι]
  have h :=
    (lowerStar (ModuleCat.{u + 1} A) c.g).rightDerivedFunctorPlusCompatibility.hom.naturality
    ((properOpenSiteExtensionIso A c.i).hom.app K)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h
  refine congrArg (fun t ↦ _ ≫ _ ≫ t) ?_
  rw [← Category.assoc]
  exact (Category.comp_id _).trans h

end AlgebraicGeometry.ProEtale
