/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ModuleAbelianDerivedDirectImageComparison


public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.RawModuleScalarSourcePrefix
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.RawModuleScalarCoefficientUnshifted
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.RawModuleScalarSheafComposition
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.RawModuleScalarSourceSquareCore

/-! # Factor identities for the source and class formula

Unfoldings of the source and class factors, and the abstract source-class square, used by
`AlgebraicGeometry.Etale.rawModuleScalar_source_class_formula`. They are stated so that their
composites carry the same objects as that formula, which keeps its kernel check small.

## References

* [Stacks, Tag 03D7]
* [Stacks, Tag 03Q8]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
universe u
open CategoryTheory Limits Opposite
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AlgebraicGeometry.Etale

theorem sheaf_source_attach
    {E B : Type*} [Category E] [Category B]
    (H : E ⥤ B) {A₁ A₂ A₃ A₄ : B} {B₁ B₂ B₃ : E}
    (f : A₁ ⟶ A₂) (p : A₂ ⟶ A₃) (v : A₃ ⟶ A₄)
    (kL : A₂ ⟶ H.obj B₂) (kE : A₁ ⟶ H.obj B₁)
    (g : B₁ ⟶ B₂) (q : B₂ ⟶ B₃) (r : H.obj B₃ ⟶ A₄)
    (ht : f ≫ kL = kE ≫ H.map g)
    (hc : p ≫ v = kL ≫ H.map q ≫ r) :
    (f ≫ p) ≫ v = kE ≫ H.map (g ≫ q) ≫ r := by
  rw [Category.assoc, hc, ← Category.assoc, ht]
  simp only [Functor.map_comp, Category.assoc]

private theorem source_class_attach
    {C₀ C₁ D₀ D₁ : Type*} [Category C₀] [Category C₁] [Category D₀] [Category D₁]
    (M : C₀ ⥤ C₁) (VA : C₁ ⥤ D₁) (VB : C₀ ⥤ D₀) (H : D₀ ⥤ D₁)
    (e : M ⋙ VA ≅ VB ⋙ H)
    {X Y : C₀} {EA : D₁} {EB : D₀} {LA : C₁}
    (cA : EA ⟶ VA.obj LA) (cB : EB ⟶ VB.obj X)
    (m : LA ⟶ M.obj X) (a : EA ⟶ H.obj EB) (z : X ⟶ Y)
    (hs : cA ≫ VA.map m = a ≫ H.map cB ≫ e.inv.app X) :
    cA ≫ VA.map m ≫ VA.map (M.map z) =
      (a ≫ H.map (cB ≫ VB.map z)) ≫ e.inv.app Y := by
  rw [← Category.assoc, hs]
  simp only [Category.assoc, Functor.map_comp]
  have hn := e.inv.naturality z
  change H.map (VB.map z) ≫ e.inv.app Y = e.inv.app X ≫ VA.map (M.map z) at hn
  rw [← hn]

theorem single_source_class_attach
    {C D E B : Type*} [Category C] [Category D] [Category E] [Category B]
    [Abelian C] [Abelian D] [Abelian E] [Abelian B]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    [HasDerivedCategory B]
    (M : C ⥤ D) (V' : D ⥤ B) (V : C ⥤ E) (H : E ⥤ B)
    [M.Additive] [V'.Additive] [V.Additive] [H.Additive]
    [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    [PreservesFiniteLimits V'] [PreservesFiniteColimits V']
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (e : M ⋙ V' ≅ V ⋙ H) (n : ℤ)
    {LA : D} {LB : C} {EA : B} {EB : E}
    (m : LA ⟶ M.obj LB) (a : EA ⟶ H.obj EB)
    (cA : EA ⟶ V'.obj LA) (cB : EB ⟶ V.obj LB)
    {Y : DerivedCategory.Plus C} (z : (DerivedCategory.Plus.singleFunctor C n).obj LB ⟶ Y)
    (hs : cA ≫ V'.map m = a ≫ H.map cB ≫ e.inv.app LB) :
    ((DerivedCategory.Plus.singleFunctor B n).map cA ≫
        (V'.mapDerivedCategoryPlusSingleFunctor n).inv.app LA :
          _ ⟶ V'.mapDerivedCategoryPlus.obj ((DerivedCategory.Plus.singleFunctor D n).obj LA)) ≫
      V'.mapDerivedCategoryPlus.map
        (X := (DerivedCategory.Plus.singleFunctor D n).obj LA)
        (Y := M.mapDerivedCategoryPlus.obj ((DerivedCategory.Plus.singleFunctor C n).obj LB))
        ((DerivedCategory.Plus.singleFunctor D n).map m ≫
          (M.mapDerivedCategoryPlusSingleFunctor n).inv.app LB :
            _ ⟶ (DerivedCategory.Plus.singleFunctor C n ⋙ M.mapDerivedCategoryPlus).obj LB) ≫
      V'.mapDerivedCategoryPlus.map (M.mapDerivedCategoryPlus.map z) =
    (((DerivedCategory.Plus.singleFunctor B n).map a ≫
        (H.mapDerivedCategoryPlusSingleFunctor n).inv.app EB :
          _ ⟶ H.mapDerivedCategoryPlus.obj ((DerivedCategory.Plus.singleFunctor E n).obj EB)) ≫
      H.mapDerivedCategoryPlus.map
        (X := (DerivedCategory.Plus.singleFunctor E n).obj EB)
        (Y := V.mapDerivedCategoryPlus.obj Y)
        (((DerivedCategory.Plus.singleFunctor E n).map cB ≫
            (V.mapDerivedCategoryPlusSingleFunctor n).inv.app LB :
              _ ⟶ V.mapDerivedCategoryPlus.obj ((DerivedCategory.Plus.singleFunctor C n).obj LB)) ≫
          V.mapDerivedCategoryPlus.map z)) ≫
      ((Functor.mapDerivedCategoryPlusCompIso M V').symm ≪≫
        Functor.mapDerivedCategoryPlusNatIso e ≪≫
          Functor.mapDerivedCategoryPlusCompIso V H).inv.app Y := by
  exact source_class_attach M.mapDerivedCategoryPlus V'.mapDerivedCategoryPlus
    V.mapDerivedCategoryPlus H.mapDerivedCategoryPlus
    ((Functor.mapDerivedCategoryPlusCompIso M V').symm ≪≫
      Functor.mapDerivedCategoryPlusNatIso e ≪≫ Functor.mapDerivedCategoryPlusCompIso V H)
    _ _ _ _ z (Functor.plus_single_source_square_core M V' V H e n m a cA cB hs)

theorem scalarSourceFactor_eq
    (Λ : Type (u + 1)) [CommRing Λ] {S Y : Scheme.{u}} (h : Y ⟶ S)
    (L : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (E : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})
    (t : E ⟶ (moduleAbelianForget Λ S).obj L) :
    scalarSourceFactor Λ h L E t =
      (DerivedCategory.Plus.singleFunctor _ 0).map
          (Y := (moduleAbelianForget Λ Y).obj ((upperStar (ModuleCat.{u + 1} Λ) h).obj L))
          ((upperStar AddCommGrpCat.{u + 1} h).map t ≫
            RawModuleScalarComparison.pullback Λ h L :
              _ ⟶ (upperStar (ModuleCat.{u + 1} Λ) h ⋙ moduleAbelianForget Λ Y).obj L) ≫
        ((moduleAbelianForget Λ Y).mapDerivedCategoryPlusSingleFunctor 0).inv.app
          ((upperStar (ModuleCat.{u + 1} Λ) h).obj L) :=
  rfl

theorem moduleSourceFactor_eq
    (Λ : Type (u + 1)) [CommRing Λ] {S Y Y' : Scheme.{u}}
    (a : Y' ⟶ Y) (h : Y ⟶ S) (h' : Y' ⟶ S) (w : a ≫ h = h')
    (L : Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    moduleSourceFactor Λ a h h' w L =
      (DerivedCategory.Plus.singleFunctor _ 0).map
          (Y := (upperStar (ModuleCat.{u + 1} Λ) a).obj ((upperStar (ModuleCat.{u + 1} Λ) h).obj L))
          ((upperStarComp (ModuleCat.{u + 1} Λ) a h h' w.symm).hom.app L) ≫
        ((upperStar (ModuleCat.{u + 1} Λ) a).mapDerivedCategoryPlusSingleFunctor 0).inv.app
          ((upperStar (ModuleCat.{u + 1} Λ) h).obj L) :=
  rfl

theorem abelianSourceFactor_eq
    {S Y Y' : Scheme.{u}} (a : Y' ⟶ Y) (h : Y ⟶ S) (h' : Y' ⟶ S) (w : a ≫ h = h')
    (E : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    abelianSourceFactor a h h' w E =
      (DerivedCategory.Plus.singleFunctor _ 0).map
          (Y := (upperStar AddCommGrpCat.{u + 1} a).obj ((upperStar AddCommGrpCat.{u + 1} h).obj E))
          ((upperStarComp AddCommGrpCat.{u + 1} a h h' w.symm).hom.app E) ≫
        ((upperStar AddCommGrpCat.{u + 1} a).mapDerivedCategoryPlusSingleFunctor 0).inv.app
          ((upperStar AddCommGrpCat.{u + 1} h).obj E) :=
  rfl

theorem rawModuleScalarSourcePrefix_eq
    (Λ : Type (u + 1)) [CommRing Λ] {W S : Scheme.{u}} (k : W ⟶ S)
    (G : Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (q : ℕ) (U : S.Etale)
    (A B : Over W) (f : A ⟶ B)
    (z : (DerivedCategory.Plus.singleFunctor _ 0).obj
        ((upperStar (ModuleCat.{u + 1} Λ) (B.hom ≫ k)).obj ((freeSheaf Λ S).obj U)) ⟶
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((upperStar (ModuleCat.{u + 1} Λ) B.hom).obj G))⟦(q : ℤ)⟧) :
    rawModuleScalarSourcePrefix Λ k G q U A B f z =
      abelianSourceFactor f.left (B.hom ≫ k) (A.hom ≫ k)
          (by rw [← Category.assoc, Over.w]) (RawModuleScalarComparison.freeAbelian S U) ≫
        (upperStar AddCommGrpCat.{u + 1} f.left).mapDerivedCategoryPlus.map
          (scalarSourceFactor Λ (B.hom ≫ k) ((freeSheaf Λ S).obj U)
            (RawModuleScalarComparison.freeAbelian S U)
            (RawModuleScalarComparison.freeMap Λ S U) ≫
            (moduleAbelianForget Λ B.left).mapDerivedCategoryPlus.map z) :=
  rfl

theorem moduleAbelianDerivedUpperStarIso_hom_app_eq
    (Λ : Type (u + 1)) [CommRing Λ] {X Y : Scheme.{u}} (g : X ⟶ Y)
    (K : DerivedCategory.Plus (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (moduleAbelianDerivedUpperStarIso Λ g).hom.app K =
      ((Functor.mapDerivedCategoryPlusCompIso (upperStar (ModuleCat.{u + 1} Λ) g)
          (moduleAbelianForget Λ X)).symm ≪≫
        Functor.mapDerivedCategoryPlusNatIso (RawModuleScalarComparison.pullbackIso Λ g) ≪≫
          Functor.mapDerivedCategoryPlusCompIso (moduleAbelianForget Λ Y)
            (upperStar AddCommGrpCat.{u + 1} g)).inv.app K := by
  simp only [moduleAbelianDerivedUpperStarIso, RawModuleScalarComparison.pullbackIso,
    Functor.plusNatIso_symm, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    NatTrans.comp_app, Category.assoc]

end AlgebraicGeometry.Etale
