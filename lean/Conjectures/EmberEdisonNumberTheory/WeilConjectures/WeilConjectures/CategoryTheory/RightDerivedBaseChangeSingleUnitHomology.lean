/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.PlusBaseChange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RightDerivedSingleUnitHomologyComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RightDerivedBaseChangeSingleUnit

/-!
# The homology unit equation for derived base change
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CategoryTheory.Functor

open Limits

variable {B B' C C' : Type*} [Category* B] [Category* B'] [Category* C] [Category* C']
  [Abelian B] [Abelian B'] [Abelian C] [Abelian C']
  [HasDerivedCategory B] [HasDerivedCategory B'] [HasDerivedCategory C] [HasDerivedCategory C']
  [EnoughInjectives B] [EnoughInjectives B']
  {G : B ⥤ C} {G' : B' ⥤ C'} {β : B ⥤ B'} {γ : C ⥤ C'}
  [G.Additive] [G'.Additive] [β.Additive] [γ.Additive]
  [PreservesFiniteLimits β] [PreservesFiniteColimits β]
  [PreservesFiniteLimits γ] [PreservesFiniteColimits γ]

/-- Degree-zero homology of the derived base-change unit equation on single complexes. -/
theorem rightDerivedBaseChange_single_unit_homology (e : G ⋙ γ ⟶ β ⋙ G') (Y : B) :
    γ.map (G.rightDerivedPlusSingleUnitHomology Y) ≫
      (γ.mapDerivedCategoryPlusHomologyFunctorIso (0 : ℕ)).hom.app
        (G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor B 0).obj Y)) ≫
      (DerivedCategory.Plus.homologyFunctor C' (0 : ℕ)).map
        ((rightDerivedFunctorPlusBaseChange e).app
          ((DerivedCategory.Plus.singleFunctor B 0).obj Y)) ≫
      (DerivedCategory.Plus.homologyFunctor C' (0 : ℕ)).map
        (G'.rightDerivedFunctorPlus.map
          ((β.mapDerivedCategoryPlusSingleFunctor 0).hom.app Y)) =
    e.app Y ≫ G'.rightDerivedPlusSingleUnitHomology (β.obj Y) := by
  let H := DerivedCategory.Plus.homologyFunctor C' (0 : ℕ)
  have hu := congrArg H.map (rightDerivedBaseChange_single_unit e Y)
  simp only [Functor.map_comp] at hu
  have hn := (γ.mapDerivedCategoryPlusHomologyFunctorIso (0 : ℕ)).hom.naturality
    (G.rightDerivedPlusSingleUnit Y)
  simp only [Functor.comp_map] at hn
  have hs := γ.mapDerivedCategoryPlusHomologyFunctorIso_hom_app_singleFunctor
    (0 : ℤ) (G.obj Y)
  dsimp only [rightDerivedPlusSingleUnitHomology]
  simp only [Functor.map_comp, Category.assoc] at *
  erw [reassoc_of% hn]
  erw [hu]
  have hs' :
      γ.map ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso 0).inv.app
        (G.obj Y)) ≫
        (γ.mapDerivedCategoryPlusHomologyFunctorIso (0 : ℕ)).hom.app
          ((DerivedCategory.Plus.singleFunctor C 0).obj (G.obj Y)) ≫
        H.map ((γ.mapDerivedCategoryPlusSingleFunctor 0).hom.app (G.obj Y)) =
      (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso 0).inv.app
        (γ.obj (G.obj Y)) := by
    apply (cancel_mono
      ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso 0).hom.app
        (γ.obj (G.obj Y)))).1
    simp only [Category.assoc]
    erw [hs]
    rw [← γ.map_comp, Iso.inv_hom_id_app, γ.map_id, Iso.inv_hom_id_app]
    rfl
  erw [reassoc_of% hs']
  have he := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso
    (C := C') 0).inv.naturality (e.app Y)
  simp only [Functor.comp_map, Functor.id_map] at he
  erw [← reassoc_of% he]
  rfl

end CategoryTheory.Functor
