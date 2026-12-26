/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleSingleFunctorMonoidalCompatibility
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.OrdinaryFiniteP1DecompositionMaps
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FiniteTwistDegreeZeroEvaluationPairing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.FiniteTwistFlatEvaluationPullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.OrdinaryFiniteUnitPullbackHom

/-! # Pullback of the finite-twist evaluation before shifting
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] AlgebraicGeometry.Etale.singleFunctorPullbackMap
universe u uB
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace AlgebraicGeometry.Etale
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint
  ModuleCat.hasColimitsOfShape ModuleCat.hasColimitsOfSize

private theorem evaluation_congr
    {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {S U : C} {V W V₁ V₂ : D}
    (q q₀ : S ⟶ U) (r r₀ : V ⟶ W) (u u₀ : F.obj U ⟶ W)
    (a : F.obj S ⟶ V₁) (b : V₁ ⟶ V₂) (c : V₂ ⟶ V)
    (hq : q = q₀) (hr : r = r₀) (hu : u = u₀)
    (h : F.map q₀ ≫ u₀ = a ≫ b ≫ c ≫ r₀) :
    F.map q ≫ u = a ≫ b ≫ c ≫ r := by
  rw [hq, hr, hu]
  exact h

private theorem constant_pullback_map
    (B : Type uB) [Category.{u + 1} B] [Abelian B]
    [IsGrothendieckAbelian.{u + 1} B] [MonoidalCategory B] [MonoidalPreadditive B]
    [SymmetricCategory B] [MonoidalClosed B] [Abelian.HasFunctorialFlatResolution B]
    (V : B) {X Y : Scheme.{u}} (f : X ⟶ Y) :
    singleFunctorPullbackMap (B := B) f ((Scheme.upperStarConstantSheafIso B f).app V).hom =
      (genericConstantIso B V f).hom := by
  delta singleFunctorPullbackMap
  rfl

private theorem positive_flat
    (A : Type (u + 1)) [CommRing A] (N : ℕ) (hN : 0 < N) (hA : (N : A) = 0)
    (T : Scheme.{u}) (hT : IsUnit (N : Γ(T, ⊤))) :
    ObjectProperty.flat (Scheme.finiteEtaleTateLine T N A hA) :=
  ObjectProperty.flat_of_tensorIso (p1DecompositionSheafProduct A N hN hA T hT)

private theorem unit_pullback_hom
    (A : Type (u + 1)) [CommRing A] {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (ordinaryFiniteUnitPullback A f).hom =
      singleFunctorPullbackMap (B := ModuleCat.{u + 1} A) f
        ((Scheme.upperStarConstantSheafIso (ModuleCat.{u + 1} A) f).app (ModuleCat.of A A)).hom :=
  (ordinaryFiniteUnitPullback_hom A f).trans (by delta singleFunctorPullbackMap; rfl)

private theorem flat_pullback
    (A : Type (u + 1)) [CommRing A] (N : ℕ) (hN : 0 < N) (hA : (N : A) = 0)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hY : IsUnit (N : Γ(Y, ⊤))) :
    (ordinaryFinitePullback A f).map
      (((derivedTensorSymmetry (ModuleCat.{u + 1} A) Y).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj
          (Scheme.finiteEtaleTateSheaf A N Y hA (-1)))).app
        (ordinaryFiniteLine A N hA Y) ≫
      singleFunctorFlatPairing
        (Scheme.finiteEtaleTateLine Y N A hA)
        (Scheme.finiteEtaleTateSheaf A N Y hA (-1))
        (ordinaryFiniteConstant A Y)
        (positive_flat A N hN hA Y hY)
        ((ihom.ev (Scheme.finiteEtaleTateLine Y N A hA)).app
          (ordinaryFiniteConstant A Y))) ≫
      singleFunctorPullbackMap (B := ModuleCat.{u + 1} A) f
        ((Scheme.upperStarConstantSheafIso (ModuleCat.{u + 1} A) f).app (ModuleCat.of A A)).hom =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} A) f).app
        ((DerivedCategory.singleFunctor _ 0).obj
          (Scheme.finiteEtaleTateSheaf A N Y hA (-1)))).app (ordinaryFiniteLine A N hA Y) ≫
      ((ordinaryFiniteTensor A X).obj ((ordinaryFinitePullback A f).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (Scheme.finiteEtaleTateSheaf A N Y hA (-1))))).map
        (singleFunctorPullbackMap (B := ModuleCat.{u + 1} A) f
          (L := Scheme.finiteEtaleTateLine Y N A hA)
          (L' := Scheme.finiteEtaleTateLine X N A hA)
          (p1DecompositionSheafPullback A N hN hA f hY 1).hom) ≫
      ((ordinaryFiniteTensor A X).map
        (singleFunctorPullbackMap (B := ModuleCat.{u + 1} A) f
          (p1DecompositionSheafPullback A N hN hA f hY (-1)).hom)).app
          (ordinaryFiniteLine A N hA X) ≫
      ((derivedTensorSymmetry (ModuleCat.{u + 1} A) X).hom.app
        ((DerivedCategory.singleFunctor _ 0).obj
          (Scheme.finiteEtaleTateSheaf A N X hA (-1)))).app
        (ordinaryFiniteLine A N hA X) ≫
      singleFunctorFlatPairing
        (Scheme.finiteEtaleTateLine X N A hA)
        (Scheme.finiteEtaleTateSheaf A N X hA (-1))
        (ordinaryFiniteConstant A X)
        (positive_flat A N hN hA X ((map_natCast f.appTop.hom N) ▸ hY.map f.appTop.hom))
        ((ihom.ev (Scheme.finiteEtaleTateLine X N A hA)).app
          (ordinaryFiniteConstant A X)) :=
  finiteTwistFlatEvaluation_pullback A N hN hA f hY
      (positive_flat A N hN hA Y hY)
      (positive_flat A N hN hA X ((map_natCast f.appTop.hom N) ▸ hY.map f.appTop.hom))

/-- The normalized finite-line evaluation commutes with derived inverse image in degree zero.
(Stacks, Tags 03PK and 06YQ.) -/
theorem finiteTwistDegreeZeroEvaluation_pullback
    (A : Type (u + 1)) [CommRing A] (N : ℕ) (hN : 0 < N) (hA : (N : A) = 0)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hY : IsUnit (N : Γ(Y, ⊤))) :
    (ordinaryFinitePullback A f).map
        (p1DecompositionDegreeZeroEvaluation A N hN hA Y hY) ≫
        (ordinaryFiniteUnitPullback A f).hom =
      ((leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} A) f).app
        ((DerivedCategory.singleFunctor _ 0).obj
          (Scheme.finiteEtaleTateSheaf A N Y hA (-1)))).app (ordinaryFiniteLine A N hA Y) ≫
      ((ordinaryFiniteTensor A X).obj ((ordinaryFinitePullback A f).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (Scheme.finiteEtaleTateSheaf A N Y hA (-1))))).map
        (singleFunctorPullbackMap (B := ModuleCat.{u + 1} A) f
          (L := Scheme.finiteEtaleTateLine Y N A hA)
          (L' := Scheme.finiteEtaleTateLine X N A hA)
          (p1DecompositionSheafPullback A N hN hA f hY 1).hom) ≫
      ((ordinaryFiniteTensor A X).map
        (singleFunctorPullbackMap (B := ModuleCat.{u + 1} A) f
          (p1DecompositionSheafPullback A N hN hA f hY (-1)).hom)).app
          (ordinaryFiniteLine A N hA X) ≫
      p1DecompositionDegreeZeroEvaluation A N hN hA X
        ((map_natCast f.appTop.hom N) ▸ hY.map f.appTop.hom) := by
  let hX := (map_natCast f.appTop.hom N) ▸ hY.map f.appTop.hom
  exact evaluation_congr (ordinaryFinitePullback A f) _ _ _ _ _ _ _ _ _
    (finiteTwistDegreeZeroEvaluation_pairing A N hN hA Y hY
      (positive_flat A N hN hA Y hY))
    (finiteTwistDegreeZeroEvaluation_pairing A N hN hA X hX
      (positive_flat A N hN hA X hX))
    (unit_pullback_hom A f)
    (flat_pullback A N hN hA f hY)

end AlgebraicGeometry.Etale
