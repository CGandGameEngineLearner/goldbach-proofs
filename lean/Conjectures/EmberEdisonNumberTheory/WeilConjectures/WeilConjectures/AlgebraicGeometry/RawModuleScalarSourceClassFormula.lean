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
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.RawModuleScalarSourceClassFactors

/-! # Source and class coherence before coefficients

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

set_option backward.isDefEq.respectTransparency false in
/-- `rawModuleScalar_source_class_formula` for an arbitrary morphism `z` of derived categories. -/
private theorem rawModuleScalar_source_class_formula_aux
    (Λ : Type (u + 1)) [CommRing Λ] {W S : Scheme.{u}} (k : W ⟶ S)
    (G : Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (q : ℕ) (U : S.Etale)
    (A B : Over W) (f : A ⟶ B)
    (z : (DerivedCategory.Plus.singleFunctor _ 0).obj
        ((upperStar (ModuleCat.{u + 1} Λ) (B.hom ≫ k)).obj ((freeSheaf Λ S).obj U)) ⟶
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((upperStar (ModuleCat.{u + 1} Λ) B.hom).obj G))⟦(q : ℤ)⟧) :
    scalarSourceFactor Λ (A.hom ≫ k) ((freeSheaf Λ S).obj U)
        (RawModuleScalarComparison.freeAbelian S U)
        (RawModuleScalarComparison.freeMap Λ S U) ≫
      (moduleAbelianForget Λ A.left).mapDerivedCategoryPlus.map
        (moduleSourceFactor Λ f.left (B.hom ≫ k) (A.hom ≫ k)
          (by rw [← Category.assoc, Over.w]) ((freeSheaf Λ S).obj U)) ≫
      (moduleAbelianForget Λ A.left).mapDerivedCategoryPlus.map
        ((upperStar (ModuleCat.{u + 1} Λ) f.left).mapDerivedCategoryPlus.map z) =
    CategoryStruct.comp
      (Y := (upperStar AddCommGrpCat.{u + 1} f.left).mapDerivedCategoryPlus.obj
        ((moduleAbelianForget Λ B.left).mapDerivedCategoryPlus.obj
          (((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((upperStar (ModuleCat.{u + 1} Λ) B.hom).obj G))⟦(q : ℤ)⟧)))
      (rawModuleScalarSourcePrefix Λ k G q U A B f z)
      ((moduleAbelianDerivedUpperStarIso Λ f.left).hom.app
        (((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((upperStar (ModuleCat.{u + 1} Λ) B.hom).obj G))⟦(q : ℤ)⟧)) := by
  let L := (freeSheaf Λ S).obj U
  let E := RawModuleScalarComparison.freeAbelian S U
  let t := RawModuleScalarComparison.freeMap Λ S U
  let M := upperStar (ModuleCat.{u + 1} Λ) f.left
  let V' := moduleAbelianForget Λ A.left
  let V := moduleAbelianForget Λ B.left
  let H := upperStar AddCommGrpCat.{u + 1} f.left
  let e := RawModuleScalarComparison.pullbackIso Λ f.left
  let w : f.left ≫ (B.hom ≫ k) = A.hom ≫ k := by rw [← Category.assoc, Over.w]
  let m := (upperStarComp (ModuleCat.{u + 1} Λ) f.left (B.hom ≫ k)
    (A.hom ≫ k) w.symm).hom.app L
  let a := (upperStarComp AddCommGrpCat.{u + 1} f.left (B.hom ≫ k)
    (A.hom ≫ k) w.symm).hom.app E
  let cA := (upperStar AddCommGrpCat.{u + 1} (A.hom ≫ k)).map t ≫
    RawModuleScalarComparison.pullback Λ (A.hom ≫ k) L
  let cB := (upperStar AddCommGrpCat.{u + 1} (B.hom ≫ k)).map t ≫
    RawModuleScalarComparison.pullback Λ (B.hom ≫ k) L
  have hs : cA ≫ V'.map m = a ≫ H.map cB ≫
      RawModuleScalarComparison.pullback Λ f.left
        ((upperStar (ModuleCat.{u + 1} Λ) (B.hom ≫ k)).obj L) :=
    sheaf_source_attach H
      ((upperStar AddCommGrpCat.{u + 1} (A.hom ≫ k)).map t)
      (RawModuleScalarComparison.pullback Λ (A.hom ≫ k) L) (V'.map m)
      ((upperStarComp AddCommGrpCat.{u + 1} f.left (B.hom ≫ k) (A.hom ≫ k) w.symm).hom.app
        ((moduleAbelianForget Λ S).obj L)) a
      ((upperStar AddCommGrpCat.{u + 1} (B.hom ≫ k)).map t)
      (RawModuleScalarComparison.pullback Λ (B.hom ≫ k) L)
      (RawModuleScalarComparison.pullback Λ f.left
        ((upperStar (ModuleCat.{u + 1} Λ) (B.hom ≫ k)).obj L))
      ((upperStarComp AddCommGrpCat.{u + 1} f.left (B.hom ≫ k) (A.hom ≫ k) w.symm).hom.naturality t)
      (rawModuleScalar_sheaf_composition Λ f.left (B.hom ≫ k) (A.hom ≫ k) w L)
  have key := single_source_class_attach
    (Y := (((DerivedCategory.Plus.singleFunctor _ 0).obj
      ((upperStar (ModuleCat.{u + 1} Λ) B.hom).obj G))⟦(q : ℤ)⟧))
    M V' V H e 0 m a cA cB z hs
  rw [← scalarSourceFactor_eq Λ (A.hom ≫ k) L E t, ← scalarSourceFactor_eq Λ (B.hom ≫ k) L E t,
    ← moduleSourceFactor_eq Λ f.left (B.hom ≫ k) (A.hom ≫ k) w L,
    ← abelianSourceFactor_eq f.left (B.hom ≫ k) (A.hom ≫ k) w E,
    ← rawModuleScalarSourcePrefix_eq Λ k G q U A B f z,
    ← moduleAbelianDerivedUpperStarIso_hom_app_eq Λ f.left] at key
  exact key

/-- Commute the source and class factors before attaching any coefficient tail. -/
theorem rawModuleScalar_source_class_formula
    (Λ : Type (u + 1)) [CommRing Λ] {W S : Scheme.{u}} (k : W ⟶ S)
    (G : Sheaf W.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (q : ℕ) (U : S.Etale)
    (A B : Over W) (f : A ⟶ B)
    (z : (higherDirectImageRawOverFunctor Λ k G (q : ℤ) U).obj (op B)) :
    scalarSourceFactor Λ (A.hom ≫ k) ((freeSheaf Λ S).obj U)
        (RawModuleScalarComparison.freeAbelian S U)
        (RawModuleScalarComparison.freeMap Λ S U) ≫
      (moduleAbelianForget Λ A.left).mapDerivedCategoryPlus.map
        (moduleSourceFactor Λ f.left (B.hom ≫ k) (A.hom ≫ k)
          (by rw [← Category.assoc, Over.w]) ((freeSheaf Λ S).obj U)) ≫
      (moduleAbelianForget Λ A.left).mapDerivedCategoryPlus.map
        ((upperStar (ModuleCat.{u + 1} Λ) f.left).mapDerivedCategoryPlus.map z) =
    rawModuleScalarSourcePrefix Λ k G q U A B f z ≫
      (moduleAbelianDerivedUpperStarIso Λ f.left).hom.app
        (((DerivedCategory.Plus.singleFunctor _ 0).obj
          ((upperStar (ModuleCat.{u + 1} Λ) B.hom).obj G))⟦(q : ℤ)⟧) := by
  exact rawModuleScalar_source_class_formula_aux Λ k G q U A B f z

end AlgebraicGeometry.Etale
