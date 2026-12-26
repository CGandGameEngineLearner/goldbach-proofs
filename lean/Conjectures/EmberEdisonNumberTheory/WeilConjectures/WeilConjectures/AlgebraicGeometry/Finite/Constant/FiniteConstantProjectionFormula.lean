/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedCategories
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Coefficients
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Noetherian.Defs
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerStarProjection
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.FlatModuleCat
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.Defs
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Free.FiniteFreeConstantProjection
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.SixFunctors.FiniteFreeApproximationTriangle
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.SixFunctors.ProjectionApproximation
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Right.RightDerivedFunctorUpperBound
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.FlatModel
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.ConstantSheafOver
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Triangulated

/-!
# The projection formula with a finitely presented constant module
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Etale

attribute [local instance] Sheaf.monoidalCategory in
private theorem isLE_derivedTensor_obj
    (B : Type u') [Category.{u + 1} B] [Abelian B] [IsGrothendieckAbelian.{u + 1} B]
    [MonoidalCategory B] [MonoidalPreadditive B] [SymmetricCategory B] [MonoidalClosed B]
    [Abelian.HasFunctorialFlatResolution B] (Z : Scheme.{u})
    (U V : DerivedCategory (Sheaf Z.smallEtaleTopology B)) (b c : ℤ)
    [U.IsLE b] [V.IsLE c] :
    (((derivedTensor B Z).obj U).obj V).IsLE (b + c) :=
  _root_.DerivedCategory.isLE_tensor U V b c

/-- The canonical projection map for a constant module, as a natural transformation in
that module. Its source is `Rf_*K ⊗^L M_Y` and its target is `Rf_*(K ⊗^L M_X)`.
It is the recorded adjunction-mate projection map, followed by the canonical identification
of the derived inverse image of the constant sheaf with the constant sheaf on the source. -/
noncomputable def finiteConstantProjectionMap
    (A : Type (u + 1)) [CommRing A] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategoryModule A X) :
    (constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A) ⋙
      _root_.DerivedCategory.singleFunctor _ 0) ⋙
        (derivedTensor (ModuleCat.{u + 1} A) Y).obj
          ((lowerStar (ModuleCat.{u + 1} A) f).rightDerivedFunctor.obj K) ⟶
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} A) ⋙
      _root_.DerivedCategory.singleFunctor _ 0) ⋙
        (derivedTensor (ModuleCat.{u + 1} A) X).obj K ⋙
          (lowerStar (ModuleCat.{u + 1} A) f).rightDerivedFunctor := by
  let C_Y := constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)
  let C_X := constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)
  let S_Y := _root_.DerivedCategory.singleFunctor
    (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) 0
  let S_X := _root_.DerivedCategory.singleFunctor
    (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)) 0
  let R := (lowerStar (ModuleCat.{u + 1} A) f).rightDerivedFunctor
  let L := (upperStar (ModuleCat.{u + 1} A) f).leftDerivedFunctor
  let T_X := (derivedTensor (ModuleCat.{u + 1} A) X).obj K
  let T_Y := (derivedTensor (ModuleCat.{u + 1} A) Y).obj (R.obj K)
  let π : (C_Y ⋙ S_Y) ⋙ T_Y ⟶ (C_Y ⋙ S_Y) ⋙ L ⋙ T_X ⋙ R :=
    Functor.whiskerLeft (C_Y ⋙ S_Y)
      ((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} A) f).app K)
  let α : C_Y ⋙ S_Y ⋙ L ⟶ C_Y ⋙ upperStar (ModuleCat.{u + 1} A) f ⋙ S_X :=
    Functor.whiskerLeft C_Y
      (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} A) f).hom
  let β : (C_Y ⋙ upperStar (ModuleCat.{u + 1} A) f) ⋙ S_X ⟶ C_X ⋙ S_X :=
    Functor.whiskerRight (Scheme.upperStarConstantSheafIso (ModuleCat.{u + 1} A) f).hom
      S_X
  -- Explicit reassociation keeps kernel checking from unfolding the derived functors.
  exact π ≫
    (Functor.associator (C_Y ⋙ S_Y) L (T_X ⋙ R)).inv ≫
    Functor.whiskerRight (Functor.associator C_Y S_Y L).hom (T_X ⋙ R) ≫
    Functor.whiskerRight α (T_X ⋙ R) ≫
    Functor.whiskerRight
      (Functor.associator C_Y (upperStar (ModuleCat.{u + 1} A) f) S_X).inv (T_X ⋙ R) ≫
    Functor.whiskerRight β (T_X ⋙ R)

/-- The projection component before the constant-pullback identification. -/
private theorem finiteConstantProjectionComponent_isIso
    (A : Type (u + 1)) [CommRing A] [IsNoetherianRing A]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (N : ℕ)
    (hcd : ∀ (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)) (q : ℕ),
      N < q → IsZero ((_root_.DerivedCategory.homologyFunctor _ (q : ℤ)).obj
        ((lowerStar (ModuleCat.{u + 1} A) f).rightDerivedFunctor.obj
          ((_root_.DerivedCategory.singleFunctor _ 0).obj F))))
    (K : DerivedCategoryModule A X)
    (hK : ∃ b : ℤ, ∀ q : ℤ, b < q →
      IsZero ((_root_.DerivedCategory.homologyFunctor _ q).obj K))
    (M : ModuleCat.{u + 1} A) [Module.FinitePresentation A M] :
    IsIso (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} A) f).app K).app
      ((_root_.DerivedCategory.singleFunctor _ 0).obj
        ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)).obj M))) := by
  classical
  let C := constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)
  let R := (lowerStar (ModuleCat.{u + 1} A) f).rightDerivedFunctor
  let L := (upperStar (ModuleCat.{u + 1} A) f).leftDerivedFunctor
  let F := (derivedTensor (ModuleCat.{u + 1} A) Y).obj (R.obj K)
  let G := L ⋙ (derivedTensor (ModuleCat.{u + 1} A) X).obj K ⋙ R
  let α : F ⟶ G := (rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} A) f).app K
  let hFs : F.CommShift ℤ := commShiftDerivedTensorObj _ (R.obj K)
  let hLs : L.CommShift ℤ := commShiftLeftDerivedUpperStar _ f
  let hRs : R.CommShift ℤ := commShiftRightDerivedLowerStar _ f
  let hGs : G.CommShift ℤ :=
    Functor.CommShift.comp (A := ℤ) L ((derivedTensor (ModuleCat.{u + 1} A) X).obj K ⋙ R)
  have hFtri : F.IsTriangulated := isTriangulated_derivedTensor_obj _ _
  have hLtri : L.IsTriangulated := isTriangulated_leftDerivedUpperStar _ f
  have hRtri : R.IsTriangulated := isTriangulated_rightDerivedLowerStar _ f
  have hTX : ((derivedTensor (ModuleCat.{u + 1} A) X).obj K).IsTriangulated :=
    isTriangulated_derivedTensor_obj _ K
  have hGtri : G.IsTriangulated :=
    (inferInstance : (L ⋙ (derivedTensor (ModuleCat.{u + 1} A) X).obj K ⋙ R).IsTriangulated)
  let τ := Functor.whiskerLeft C.mapDerivedCategory α
  obtain ⟨b, hb⟩ := hK
  have hKb : K.IsLE b := (_root_.DerivedCategory.isLE_iff K b).2 hb
  have hdim (E : DerivedCategoryModule A X) (c : ℤ) (hE : E.IsLE c) :
      (R.obj E).IsLE (c + N) :=
    (lowerStar (ModuleCat.{u + 1} A) f).isLE_rightDerivedFunctor_obj_of_dimension N
      (fun V q hq ↦ Functor.isZero_rightDerived_of_isZero_homology
        (lowerStar (ModuleCat.{u + 1} A) f) V q (hcd V q hq)) E c hE
  have hRK : (R.obj K).IsLE (b + N) := hdim K b hKb
  have hFB (E : _root_.DerivedCategory (ModuleCat.{u + 1} A)) (c : ℤ)
      (hE : E.IsLE c) : ((C.mapDerivedCategory ⋙ F).obj E).IsLE (c + (b + N)) := by
    have hCE := C.isLE_mapDerivedCategory_obj E c
    have h := isLE_derivedTensor_obj (ModuleCat.{u + 1} A) Y (R.obj K)
      (C.mapDerivedCategory.obj E) (b + N) c
    rw [Int.add_comm c (b + (N : ℤ))]
    exact h
  have hGB (E : _root_.DerivedCategory (ModuleCat.{u + 1} A)) (c : ℤ)
      (hE : E.IsLE c) : ((C.mapDerivedCategory ⋙ G).obj E).IsLE (c + (b + N)) := by
    have hCE := C.isLE_mapDerivedCategory_obj E c
    have hU := Functor.isLE_mapDerivedCategory_obj
      (upperStar (ModuleCat.{u + 1} A) f) (C.mapDerivedCategory.obj E) c
    have hLE : (L.obj (C.mapDerivedCategory.obj E)).IsLE c :=
      _root_.DerivedCategory.TStructure.t.isLE_of_iso
        ((leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} A) f).symm.app
          (C.mapDerivedCategory.obj E)) c
    have ht := isLE_derivedTensor_obj (ModuleCat.{u + 1} A) X K
      (L.obj (C.mapDerivedCategory.obj E)) b c
    have h := hdim (((derivedTensor (ModuleCat.{u + 1} A) X).obj K).obj
      (L.obj (C.mapDerivedCategory.obj E))) (b + c) ht
    have heq : c + (b + (N : ℤ)) = b + c + N := by omega
    rw [heq]
    exact h
  have hτ : IsIso (τ.app ((_root_.DerivedCategory.singleFunctor _ 0).obj M)) := by
    apply _root_.DerivedCategory.isIso_app_of_approximations
      (C.mapDerivedCategory ⋙ F) (C.mapDerivedCategory ⋙ G) τ _ (b + N) hFB hGB
    intro c
    obtain ⟨P, a, z, T, ha, hz, hfree, hT, h₁, h₂, hcone⟩ :=
      _root_.DerivedCategory.exists_finiteFree_approximation_triangle A M c
    refine ⟨T, hT, h₂, hcone, ?_⟩
    rw [h₁]
    have := ha
    have := hz
    dsimp only [τ, Functor.whiskerLeft_app]
    have hf := isIso_projectionMap_bounded_finiteFree_constant A f K P a z hfree
    exact hf
  have hα : IsIso (α.app ((_root_.DerivedCategory.singleFunctor _ 0).obj (C.obj M))) := by
    let e := (C.mapDerivedCategorySingleFunctor 0).app M
    exact (NatTrans.isIso_app_iff_of_iso (F := F) (G := G) α e).1 hτ
  dsimp only [α, C] at hα
  exact hα

/-- With a uniform all-sheaf cohomological-dimension bound and Noetherian coefficients,
the canonical projection map is an isomorphism for a bounded-above complex and a finitely
presented constant module. Naturality in `M` is built into `finiteConstantProjectionMap`. -/
theorem isIso_finiteConstantProjectionMap
    (A : Type (u + 1)) [CommRing A] [IsNoetherianRing A]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (N : ℕ)
    (hcd : ∀ (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)) (q : ℕ),
      N < q → IsZero ((_root_.DerivedCategory.homologyFunctor _ (q : ℤ)).obj
        ((lowerStar (ModuleCat.{u + 1} A) f).rightDerivedFunctor.obj
          ((_root_.DerivedCategory.singleFunctor _ 0).obj F))))
    (K : DerivedCategoryModule A X)
    (hK : ∃ b : ℤ, ∀ q : ℤ, b < q →
      IsZero ((_root_.DerivedCategory.homologyFunctor _ q).obj K))
    (M : ModuleCat.{u + 1} A) [Module.FinitePresentation A M] :
    IsIso ((finiteConstantProjectionMap A f K).app M) := by
  have hα := finiteConstantProjectionComponent_isIso A f N hcd K hK M
  dsimp only [finiteConstantProjectionMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  refine IsIso.comp_isIso' ?_ ?_
  · exact hα
  · infer_instance

end AlgebraicGeometry.Etale
