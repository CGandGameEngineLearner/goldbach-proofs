/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ModuleCechComparison

/-! # Commuting squares for a lift between module injective resolutions

## References

* [Stacks, Cohomology of Sheaves, Tag 01EQ]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

local instance localInst_ModuleCechLiftSquares_1 (R : Type u) [Ring R] (J : Type v) [Small.{u} J] :
    HasLimitsOfShape (Discrete J) (ModuleCat.{u} R) :=
  ModuleCat.hasLimitsOfShape

/-- Restrictions of global sections commute with coefficient morphisms. -/
private theorem moduleCechZero_naturality {X : Scheme.{u}} {ι : Type u}
    (U : ι → X.Opens) {F G : X.Modules} (f : F ⟶ G) :
    moduleCechZero U F ≫
        ((CategoryTheory.cechComplexFunctor U).map
          ((PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op).map
            f.val)).f 0 =
      (RingedSpace.globalSectionsFunctor X.toRingedSpace).map f ≫ moduleCechZero U G := by
  apply Pi.hom_ext
  intro y
  dsimp [moduleCechZero, CategoryTheory.cechComplexFunctor,
    FormalCoproduct.cochainComplexFunctor, FormalCoproduct.cosimplicialObjectFunctor,
    FormalCoproduct.evalOp, AlgebraicTopology.alternatingCofaceMapComplex,
    AlgebraicTopology.AlternatingCofaceMapComplex.map]
  simp only [Category.assoc]
  erw [Limits.Pi.map_π (C := ModuleCat.{u} Γ(X, ⊤)),
    Pi.lift_comp_π_assoc (C := ModuleCat.{u} Γ(X, ⊤)), Pi.lift_comp_π (C := ModuleCat.{u} Γ(X, ⊤))]
  ext x
  simp only [ModuleCat.comp_apply]
  exact PresheafOfModules.naturality_apply f.val _ x

/-- Applying the Cech functor and totalization to a lift of a module morphism gives
commuting squares with both comparison augmentations (Stacks, Tag 01EQ). -/
theorem moduleCechLiftSquares {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    {F G : X.Modules} (φ : F ⟶ G) (I : InjectiveResolution F)
    (J : InjectiveResolution G) (ψ : I.cocomplex ⟶ J.cocomplex)
    (hψ : I.ι.f 0 ≫ ψ.f 0 = φ ≫ J.ι.f 0) :
    let T := HomologicalComplex₂.total.map
      ((SheafOfModules.forget X.ringCatSheaf ⋙
        PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op ⋙
          CategoryTheory.cechComplexFunctor U).mapHomologicalComplex
            (ComplexShape.up ℕ) |>.map ψ) (ComplexShape.up ℕ)
    moduleCechAlpha U I ≫ T =
      ((RingedSpace.globalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
        (ComplexShape.up ℕ)).map ψ ≫ moduleCechAlpha U J ∧
    moduleCechBeta U I ≫ T =
      (CategoryTheory.cechComplexFunctor U).map
        ((PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op).map
          φ.val) ≫ moduleCechBeta U J := by
  dsimp only
  constructor
  · apply HomologicalComplex.Hom.ext
    funext n
    dsimp only [HomologicalComplex.comp_f, moduleCechAlpha,
      moduleCechAlphaComponent]
    rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact moduleCechZero_naturality U (ψ.f n)
  · apply HomologicalComplex.Hom.ext
    funext n
    dsimp only [HomologicalComplex.comp_f, moduleCechBeta,
      moduleCechBetaComponent]
    rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
    let C := SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.forgetToPresheafModuleCat (op ⊤) isTerminalTop.op ⋙
        CategoryTheory.cechComplexFunctor U
    change (C.map (I.ι.f 0)).f n ≫ (C.map (ψ.f 0)).f n ≫ _ =
      (C.map φ).f n ≫ (C.map (J.ι.f 0)).f n ≫ _
    rw [← Category.assoc, ← Category.assoc, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, ← C.map_comp, ← C.map_comp, hψ]
    rfl

end AlgebraicGeometry.Scheme.Modules
