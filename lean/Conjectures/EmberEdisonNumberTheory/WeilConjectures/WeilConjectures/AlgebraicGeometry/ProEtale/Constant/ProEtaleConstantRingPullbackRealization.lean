/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantOpenSquareExchange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Derived.ProEtaleDerivedPullbackCoherence
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.UpperLowerStar
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.FiniteIntrinsicPullbackUnitComposition
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedExactSquareComposition
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.RestrictScalars
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicConjugateComparisonTransport

/-!
# The realization of pro-étale sheaves of modules and the constant-ring pullbacks

For a finite ring `A`, the realization `E_X` of pro-étale sheaves of `A`-modules on `X` as modules
over the constant ring sheaf intertwines the pro-étale inverse image with the constant-ring
inverse image, on sheaves and on derived categories. These comparisons are compatible with the
composition isomorphisms of the inverse images.

## Main definitions

* `AlgebraicGeometry.Scheme.proEtaleConstantRingPullbackRealizationIso`: the comparison
  `E_Y ⋙ f^* ≅ f^* ⋙ E_X` on sheaves.
* `AlgebraicGeometry.Scheme.proEtaleConstantRingDerivedPullbackRealizationIso`: the comparison
  `Lf^* ⋙ D(E_X) ≅ D(E_Y) ⋙ Lf^*` on derived categories.

## Main statements

* `AlgebraicGeometry.Scheme.proEtaleConstantRingDerivedPullbackRealizationIso_comp`: the derived
  comparisons are compatible with the composition isomorphisms of the derived inverse images.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.Scheme

-- Keep unification from unfolding the realization equivalences and the derived functors.
attribute [local irreducible] sfIntrinsicModuleEquivalence Functor.mapDerivedCategory
  Functor.rightDerivedFunctor HasDerivedCategory.standard

private theorem change_pull_models
    {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [Category C₀] [Category C₁] [Category C₂]
    [Category D₀] [Category D₁] [Category D₂]
    (F : C₀ ⥤ C₁) (G : C₁ ⥤ C₂) (H : C₀ ⥤ C₂)
    (S f : D₀ ⥤ D₁) (T g : D₁ ⥤ D₂) (U h : D₀ ⥤ D₂)
    (E₀ : C₀ ⥤ D₀) (E₁ : C₁ ⥤ D₁) (E₂ : C₂ ⥤ D₂)
    (lF : F ⋙ E₁ ≅ E₀ ⋙ S) (lG : G ⋙ E₂ ≅ E₁ ⋙ T)
    (lH : H ⋙ E₂ ≅ E₀ ⋙ U)
    (eF : f ≅ S) (eG : g ≅ T) (eH : h ≅ U)
    (k : H ≅ F ⋙ G) (kt : U ≅ S ⋙ T) (kc : h ≅ f ⋙ g)
    (hm : eH ≪≫ kt = kc ≪≫ Functor.isoWhiskerLeft f eG ≪≫
      Functor.isoWhiskerRight eF T)
    (M : C₀)
    (hnative : E₂.map (k.hom.app M) ≫ lG.hom.app (F.obj M) ≫
      T.map (lF.hom.app M) = lH.hom.app M ≫ kt.hom.app (E₀.obj M)) :
    E₂.map (k.hom.app M) ≫
      (lG ≪≫ Functor.isoWhiskerLeft E₁ eG.symm).hom.app (F.obj M) ≫
      g.map ((lF ≪≫ Functor.isoWhiskerLeft E₀ eF.symm).hom.app M) =
    (lH ≪≫ Functor.isoWhiskerLeft E₀ eH.symm).hom.app M ≫
      kc.hom.app (E₀.obj M) := by
  apply (cancel_mono
    (eG.hom.app (f.obj (E₀.obj M)) ≫ T.map (eF.hom.app (E₀.obj M)))).mp
  have hn := eG.hom.naturality
    ((lF ≪≫ Functor.isoWhiskerLeft E₀ eF.symm).hom.app M)
  have he := congrArg (fun a ↦ a.hom.app (E₀.obj M)) hm
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    NatTrans.comp_app] at he hn ⊢
  dsimp only [Functor.comp_obj] at hn
  simp only [Category.assoc]
  rw [reassoc_of% hn]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    ← T.map_comp, Iso.inv_hom_id_app, Category.comp_id]
  rw [hnative, ← he]
  simp only [Iso.inv_hom_id_app_assoc]

private theorem model_comp
    (A : Type u) [CommRing A] [Finite A]
    {X Y Z : Scheme.{u}} (h : Z ⟶ Y) (f : Y ⟶ X) :
    let a := (proEtaleConstantRingPullbackComposition_ordinary h f A).choose
    openSquarePullbackModel A (h ≫ f) ≪≫ sfIntrinsicPullbackComp A h f =
      a ≪≫ Functor.isoWhiskerLeft (proEtaleConstantRingPullback A f)
          (openSquarePullbackModel A h) ≪≫
        Functor.isoWhiskerRight (openSquarePullbackModel A f) (sfIntrinsicPullback A h) := by
  dsimp only
  let a := (proEtaleConstantRingPullbackComposition_ordinary h f A).choose
  have ha := (proEtaleConstantRingPullbackComposition_ordinary h f A).choose_spec.1
  have he (T V : Scheme.{u}) (g : T ⟶ V) :=
    (openSquarePullbackModel_existsUnique A g).exists.choose_spec
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply ((proEtaleConstantRingAdjunction A (h ≫ f)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext z
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
  change ((sfIntrinsicPullbackComp A h f).hom.app M).val.app _
      (((openSquarePullbackModel A (h ≫ f)).hom.app M).val.app _
        (((proEtaleConstantRingAdjunction A (h ≫ f)).unit.app M).val.app U z)) = _
  erw [he Z X (h ≫ f), finiteIntrinsicPullback_unit_comp]
  let v := (openSquarePullbackModel A h).hom.app
      ((proEtaleConstantRingPullback A f).obj M) ≫
    (sfIntrinsicPullback A h).map ((openSquarePullbackModel A f).hom.app M)
  symm
  change v.val.app _ ((a.hom.app M).val.app _
    (((proEtaleConstantRingAdjunction A (h ≫ f)).unit.app M).val.app U z)) = _
  refine (congrArg (fun t ↦ v.val.app _ t) (ha M U.unop z)).trans ?_
  refine (PresheafOfModules.naturality_apply v.val
    ((MorphismProperty.Over.pullbackComp h f).hom.app U.unop).op _).trans ?_
  congr 1
  change ((sfIntrinsicPullback A h).map ((openSquarePullbackModel A f).hom.app M)).val.app _
    (((openSquarePullbackModel A h).hom.app
      ((proEtaleConstantRingPullback A f).obj M)).val.app _
      (((proEtaleConstantRingAdjunction A h).unit.app
        ((proEtaleConstantRingPullback A f).obj M)).val.app _
        (((proEtaleConstantRingAdjunction A f).unit.app M).val.app U z))) = _
  erw [he Z Y h]
  have hn := congrArg (fun k ↦ k.val.app
      (Opposite.op ((proEtaleBaseChange f).obj U.unop))
      (((proEtaleConstantRingAdjunction A f).unit.app M).val.app U z))
    ((sfIntrinsicConstantModuleAdjunction h A).unit.naturality
      ((openSquarePullbackModel A f).hom.app M))
  change ((sfIntrinsicConstantModuleAdjunction h A).unit.app
      ((sfIntrinsicPullback A f).obj M)).val.app _
      (((openSquarePullbackModel A f).hom.app M).val.app _
        (((proEtaleConstantRingAdjunction A f).unit.app M).val.app U z)) =
    ((sfIntrinsicPullback A h).map ((openSquarePullbackModel A f).hom.app M)).val.app _
      (((sfIntrinsicConstantModuleAdjunction h A).unit.app
        ((proEtaleConstantRingPullback A f).obj M)).val.app _
          (((proEtaleConstantRingAdjunction A f).unit.app M).val.app U z)) at hn
  erw [← hn, he Y X f]
  rfl

/-- The realization `E` of pro-étale sheaves of `A`-modules as modules over the constant ring
sheaf intertwines the pro-étale inverse image with the constant-ring inverse image:
`E_Y ⋙ f^* ≅ f^* ⋙ E_X`. -/
def proEtaleConstantRingPullbackRealizationIso (A : Type u) [CommRing A] [Finite A]
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (sfIntrinsicModuleEquivalence Y A).functor ⋙ proEtaleConstantRingPullback A f ≅
      upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f ⋙
        (sfIntrinsicModuleEquivalence X A).functor :=
  Functor.isoWhiskerLeft (sfIntrinsicModuleEquivalence Y A).functor
      (openSquarePullbackModel A f) ≪≫
    (sfIntrinsicModuleEquivalence Y A).funInvIdAssoc _

private theorem ordinary_comp_square
    (A : Type u) [CommRing A] [Finite A]
    {X Y Z : Scheme.{u}} (h : Z ⟶ Y) (f : Y ⟶ X)
    (M : Sheaf (Scheme.ProEt.topology X)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) :
    let a := (proEtaleConstantRingPullbackComposition_ordinary h f A).choose
    (sfIntrinsicModuleEquivalence Z A).functor.map
        ((upperStarComp (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) h f).hom.app M) ≫
      (proEtaleConstantRingPullbackRealizationIso A h).inv.app
        ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).obj M) ≫
      (proEtaleConstantRingPullback A h).map
        ((proEtaleConstantRingPullbackRealizationIso A f).inv.app M) =
    (proEtaleConstantRingPullbackRealizationIso A (h ≫ f)).inv.app M ≫
      a.hom.app ((sfIntrinsicModuleEquivalence X A).functor.obj M) := by
  let EX := sfIntrinsicModuleEquivalence X A
  let EY := sfIntrinsicModuleEquivalence Y A
  let EZ := sfIntrinsicModuleEquivalence Z A
  let F := upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f
  let G := upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) h
  let H := upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) (h ≫ f)
  let k := upperStarComp (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) h f
  have hn := AlgebraicGeometry.Scheme.transport_comp_square EX EY EZ F G H k M
  have hh := change_pull_models F G H
    (sfIntrinsicPullback A f) (proEtaleConstantRingPullback A f)
    (sfIntrinsicPullback A h) (proEtaleConstantRingPullback A h)
    (sfIntrinsicPullback A (h ≫ f)) (proEtaleConstantRingPullback A (h ≫ f))
    EX.functor EY.functor EZ.functor
    (EX.funInvIdAssoc (F ⋙ EY.functor)).symm
    (EY.funInvIdAssoc (G ⋙ EZ.functor)).symm
    (EX.funInvIdAssoc (H ⋙ EZ.functor)).symm
    (openSquarePullbackModel A f) (openSquarePullbackModel A h)
    (openSquarePullbackModel A (h ≫ f)) k (sfIntrinsicPullbackComp A h f)
    (proEtaleConstantRingPullbackComposition_ordinary h f A).choose
    (model_comp A h f) M hn
  dsimp only [EX, EY, EZ, F, G, H, k, proEtaleConstantRingPullbackRealizationIso,
    Iso.trans, Iso.symm, Functor.isoWhiskerLeft, Functor.whiskerLeft] at hh ⊢
  exact hh

private theorem exact_comp_square
    (A : Type u) [CommRing A] [Finite A]
    {X Y Z : Scheme.{u}} (h : Z ⟶ Y) (f : Y ⟶ X)
    (M : DerivedCategory (Sheaf (ProEt.topology X)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))) :
    let F := upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f
    let G := upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) h
    let E := (sfIntrinsicModuleEquivalence Z A).functor.mapDerivedCategory
    E.map ((Functor.mapDerivedCategoryNatIso
          (upperStarComp (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) h f) ≪≫
        (Functor.mapDerivedCategoryCompIso F G).symm).hom.app M) ≫
      (Functor.mapDerivedCategorySquareIso.{u+2,u+2,u+2,u+2,
          u+1,u+2,u+2,u+1,u+1,u+1,u+1,u+1}
          (proEtaleConstantRingPullbackRealizationIso A h).symm).hom.app
        (F.mapDerivedCategory.obj M) ≫
      (proEtaleConstantRingDerivedPullback A h).map
        ((Functor.mapDerivedCategorySquareIso.{u+2,u+2,u+2,u+2,
          u+1,u+2,u+2,u+1,u+1,u+1,u+1,u+1}
          (proEtaleConstantRingPullbackRealizationIso A f).symm).hom.app M) =
      (Functor.mapDerivedCategorySquareIso.{u+2,u+2,u+2,u+2,
          u+1,u+2,u+2,u+1,u+1,u+1,u+1,u+1}
          (proEtaleConstantRingPullbackRealizationIso A (h ≫ f)).symm).hom.app M ≫
        (proEtaleConstantRingPullbackComposition h f A).inv.app
          ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.obj M) := by
  let B := ModuleCat.{u + 1} (ULift.{u + 1, u} A)
  have e := Functor.mapDerivedCategorySquareIso_comp.{u+2,u+2,u+2,u+2,u+2,u+2,
      u+1,u+1,u+1,u+1,u+1,u+1,u+2,u+1,u+1,u+2,u+2,u+1}
    (upperStar B f) (upperStar B h) (upperStar B (h ≫ f))
    (proEtaleConstantRingPullback A f) (proEtaleConstantRingPullback A h)
    (proEtaleConstantRingPullback A (h ≫ f))
    (sfIntrinsicModuleEquivalence X A).functor
    (sfIntrinsicModuleEquivalence Y A).functor
    (sfIntrinsicModuleEquivalence Z A).functor
    (proEtaleConstantRingPullbackRealizationIso A f).symm
    (proEtaleConstantRingPullbackRealizationIso A h).symm
    (proEtaleConstantRingPullbackRealizationIso A (h ≫ f)).symm (upperStarComp B h f)
    (proEtaleConstantRingPullbackComposition_ordinary h f A).choose
    (ordinary_comp_square A h f)
  rw [(proEtaleConstantRingPullbackComposition_ordinary h f A).choose_spec.2] at e
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.comp_obj, Category.id_comp, Category.comp_id, Category.assoc,
    proEtaleConstantRingDerivedPullback] using congrArg (fun t ↦ t.hom.app M) e

/-- The realization of pro-étale sheaves of `A`-modules as modules over the constant ring sheaf
intertwines the derived pro-étale inverse image with the derived constant-ring inverse image:
`Lf^* ⋙ D(E_X) ≅ D(E_Y) ⋙ Lf^*`. -/
def proEtaleConstantRingDerivedPullbackRealizationIso (A : Type u) [CommRing A] [Finite A]
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).leftDerivedFunctor ⋙
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory ≅
      (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory ⋙
        proEtaleConstantRingDerivedPullback A f :=
  Functor.isoWhiskerRight
      (upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A))
        f).leftDerivedFunctorIsoMapDerivedCategory
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory ≪≫
    (Functor.mapDerivedCategorySquareIso.{u+2,u+2,u+2,u+2,
      u+2,u+1,u+2,u+1,u+1,u+1,u+1,u+1} (proEtaleConstantRingPullbackRealizationIso A f)).symm

/-- The comparisons `Lf^* ⋙ D(E_X) ≅ D(E_Y) ⋙ Lf^*` are compatible with the composition
isomorphisms of the derived pro-étale and constant-ring inverse images. -/
theorem proEtaleConstantRingDerivedPullbackRealizationIso_comp
    (A : Type u) [CommRing A] [Finite A]
    {X Y Z : Scheme.{u}} (h : Z ⟶ Y) (f : Y ⟶ X)
    (M : DerivedCategory (Sheaf (ProEt.topology X)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))) :
    (sfIntrinsicModuleEquivalence Z A).functor.mapDerivedCategory.map
        ((leftDerivedUpperStarComp
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) h f).hom.app M) ≫
      (proEtaleConstantRingDerivedPullbackRealizationIso A h).hom.app
        ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).leftDerivedFunctor.obj M) ≫
      (proEtaleConstantRingDerivedPullback A h).map
        ((proEtaleConstantRingDerivedPullbackRealizationIso A f).hom.app M) =
      (proEtaleConstantRingDerivedPullbackRealizationIso A (h ≫ f)).hom.app M ≫
        (proEtaleConstantRingPullbackComposition h f A).inv.app
          ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.obj M) := by
  let B := ModuleCat.{u + 1} (ULift.{u + 1, u} A)
  have e := exact_comp_square A h f M
  have hs (T V : Scheme.{u}) (a : T ⟶ V) :
      (Functor.mapDerivedCategorySquareIso
        (proEtaleConstantRingPullbackRealizationIso A a).symm).hom =
        (Functor.mapDerivedCategorySquareIso
          (proEtaleConstantRingPullbackRealizationIso A a)).inv := by
    simp only [Functor.mapDerivedCategorySquareIso, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Functor.mapDerivedCategoryNatIso_symm,
      Category.assoc]
  rw [hs _ _ h, hs _ _ f, hs _ _ (h ≫ f)] at e
  have hn := (Functor.mapDerivedCategorySquareIso
    (proEtaleConstantRingPullbackRealizationIso A h)).inv.naturality
      ((leftDerivedUpperStarIsoMapDerivedCategory B f).inv.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [leftDerivedUpperStarComp_hom_app]
  simp only [proEtaleConstantRingDerivedPullbackRealizationIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.map_comp, Category.assoc,
    leftDerivedUpperStarIsoMapDerivedCategory, Iso.symm_hom]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc]
  dsimp only [B, leftDerivedUpperStarIsoMapDerivedCategory] at hn
  rw [reassoc_of% hn]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc]
  dsimp only at e
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp,
    Category.assoc] using
    congrArg (fun z ↦ (sfIntrinsicModuleEquivalence Z A).functor.mapDerivedCategory.map
      ((upperStar B (h ≫ f)).leftDerivedFunctorIsoMapDerivedCategory.hom.app M) ≫ z) e

end AlgebraicGeometry.Scheme
