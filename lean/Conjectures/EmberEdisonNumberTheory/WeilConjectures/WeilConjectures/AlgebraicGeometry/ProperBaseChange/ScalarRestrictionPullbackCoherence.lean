/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Bounded.BoundedConstructibleTowerSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Ring.ProEtaleRingSheafChangeAdjunctionSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients

/-!
# Coherence of scalar restriction, scalar extension and inverse image

Computations on localized complexes of the canonical comparisons between derived scalar
restriction, derived scalar extension and exact inverse image of pro-étale module sheaves.

## Main statements

- `AlgebraicGeometry.Scheme.pbcDerivedRestrictComp_hom_app_Q`: the composition comparison of
  derived scalar restrictions on a localized complex.
- `AlgebraicGeometry.Scheme.pbcReductionTransition_kFlat`: the derived reduction transition on
  a K-flat complex.
- `AlgebraicGeometry.Scheme.restrictionDerivedPullback_comp`: the comparison of scalar
  restriction with inverse image is compatible with composition of coefficient maps.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Scheme

/-- The inverse of `Functor.mapDerivedCategoryNatIso` on a localized complex is the localized
inverse of the underlying isomorphism. -/
@[reassoc]
theorem mapDerivedCategoryNatIso_inv_fac {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : F ≅ G)
    (K : CochainComplex C ℤ) :
    (Functor.mapDerivedCategoryNatIso e).inv.app (DerivedCategory.Q.obj K) ≫
        F.mapDerivedCategoryFactors.hom.app K =
      G.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.inv (.up ℤ)).app K) := by
  rw [← cancel_epi ((Functor.mapDerivedCategoryNatIso e).hom.app _), Iso.hom_inv_id_app_assoc,
    Functor.mapDerivedCategoryNatIso_fac_assoc, ← Functor.map_comp, ← NatTrans.comp_app,
    ← NatTrans.mapHomologicalComplex_comp, Iso.hom_inv_id, NatTrans.mapHomologicalComplex_id]
  simp

variable (Y : Scheme.{u})

variable {Y} in
/-- The composition comparison of derived scalar restrictions on a localized complex is the
localized strict comparison. -/
@[reassoc]
theorem pbcDerivedRestrictComp_hom_app_Q
    {R₁ R₂ R₃ : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
    (φ : R₁ ⟶ R₂) (ψ : R₂ ⟶ R₃) (χ : R₁ ⟶ R₃) (h : φ ≫ ψ = χ)
    (P : CochainComplex (pbcModules Y R₃) ℤ) :
    (pbcDerivedRestrictComp φ ψ χ h).hom.app (DerivedCategory.Q.obj P) ≫
        (pbcRestrict χ).mapDerivedCategoryFactors.hom.app P =
      (pbcDerivedRestrict φ).map ((pbcRestrict ψ).mapDerivedCategoryFactors.hom.app P) ≫
        (pbcRestrict φ).mapDerivedCategoryFactors.hom.app
          (((pbcRestrict ψ).mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (pbcRestrictComp φ ψ χ h).hom (.up ℤ)).app P) := by
  simp only [pbcDerivedRestrictComp, Iso.trans_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, Category.assoc]
  erw [Functor.mapDerivedCategoryNatIso_fac]
  erw [Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp]
  congr 3

/-- The inverse composition comparison of derived scalar restrictions on a localized
complex is the localized inverse strict comparison. -/
@[reassoc]
theorem pbcDerivedRestrictComp_inv_app_Q
    {R₁ R₂ R₃ : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
    (φ : R₁ ⟶ R₂) (ψ : R₂ ⟶ R₃) (χ : R₁ ⟶ R₃) (h : φ ≫ ψ = χ)
    (P : CochainComplex (pbcModules Y R₃) ℤ) :
    (pbcDerivedRestrictComp φ ψ χ h).inv.app (DerivedCategory.Q.obj P) ≫
        (pbcDerivedRestrict φ).map ((pbcRestrict ψ).mapDerivedCategoryFactors.hom.app P) ≫
        (pbcRestrict φ).mapDerivedCategoryFactors.hom.app
          (((pbcRestrict ψ).mapHomologicalComplex (.up ℤ)).obj P) =
      (pbcRestrict χ).mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (pbcRestrictComp φ ψ χ h).inv (.up ℤ)).app P) := by
  rw [← cancel_epi ((pbcDerivedRestrictComp φ ψ χ h).hom.app (DerivedCategory.Q.obj P)),
    Iso.hom_inv_id_app_assoc, pbcDerivedRestrictComp_hom_app_Q_assoc, ← Functor.map_comp,
    ← NatTrans.comp_app, ← NatTrans.mapHomologicalComplex_comp, Iso.hom_inv_id,
    NatTrans.mapHomologicalComplex_id]
  simp only [Functor.comp_obj, NatTrans.id_app, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

/-- On a K-flat complex, the derived reduction transition is the localized strict adjunct
of the lower scalar-extension unit. -/
theorem pbcReductionTransition_kFlat
    {R₀ R₁ R₂ : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
    (c : R₀ ⟶ R₁) (q : R₁ ⟶ R₂) (a : R₀ ⟶ R₂) (hc : c ≫ q = a)
    (t : pbcExtend c ⟶ pbcExtend a ⋙ pbcRestrict q)
    (ht : (pbcScalarAdjunction c).unit ≫ Functor.whiskerRight t (pbcRestrict c) =
      (pbcScalarAdjunction a).unit ≫
        Functor.whiskerLeft (pbcExtend a) (pbcRestrictComp c q a hc).inv)
    (P : CochainComplex (pbcModules Y R₀) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients (R := R₀) P) :
    pbcReductionTransition c q a hc (DerivedCategory.Q.obj P) ≫
        (pbcDerivedRestrict q).map (pbcComplexCounit a P) ≫
        (pbcRestrict q).mapDerivedCategoryFactors.hom.app
          (((pbcExtend a).mapHomologicalComplex (.up ℤ)).obj P) =
      pbcComplexCounit c P ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex t (.up ℤ)).app P) := by
  apply ((pbcDerivedScalarAdjunction c).homEquiv _ _).injective
  rw [← cancel_mono ((pbcRestrict c).mapDerivedCategoryFactors.hom.app
    (((pbcExtend a ⋙ pbcRestrict q).mapHomologicalComplex (.up ℤ)).obj P))]
  simp only [Adjunction.homEquiv_naturality_right, pbcReductionTransition,
    Equiv.apply_symm_apply, Functor.map_comp, Category.assoc]
  rw [Adjunction.homEquiv_unit, Category.assoc]
  erw [Functor.mapDerivedCategoryFactors_hom_naturality]
  erw [reassoc_of% ((pbcDerivedScalarAdjunction_exists c).exists.choose_spec P hP)]
  have hn := (pbcDerivedRestrictComp c q a hc).inv.naturality (pbcComplexCounit a P)
  erw [← reassoc_of% hn]
  erw [pbcDerivedRestrictComp_inv_app_Q Y c q a hc]
  erw [reassoc_of% ((pbcDerivedScalarAdjunction_exists a).exists.choose_spec P hP)]
  simp only [← Functor.map_comp]
  congr 1
  apply HomologicalComplex.Hom.ext
  funext i
  exact congrArg (fun τ ↦ τ.app (P.X i)) ht.symm

variable {Y} in
/-- The reduction transition of derived scalar extension is natural. -/
@[reassoc]
theorem pbcReductionTransition_naturality
    {R₀ R₁ R₂ : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
    (c : R₀ ⟶ R₁) (q : R₁ ⟶ R₂) (a : R₀ ⟶ R₂) (hc : c ≫ q = a)
    {K K' : DerivedCategory (pbcModules Y R₀)} (f : K ⟶ K') :
    (pbcDerivedExtend c).map f ≫ pbcReductionTransition c q a hc K' =
      pbcReductionTransition c q a hc K ≫
        (pbcDerivedRestrict q).map ((pbcDerivedExtend a).map f) := by
  apply ((pbcDerivedScalarAdjunction c).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [pbcReductionTransition, Equiv.apply_symm_apply, Category.assoc]
  rw [← (pbcDerivedScalarAdjunction a).unit_naturality_assoc]
  congr 1
  exact (pbcDerivedRestrictComp c q a hc).inv.naturality ((pbcDerivedExtend a).map f)


variable {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- The adjunct of the strict comparison of scalar restriction with inverse image is the
restricted unit followed by the direct-image comparison. -/
theorem restrictionPullbackInv_homEquiv {R₀ R₁ : Sheaf (ProEt.topology X) CommRingCat.{u + 1}}
    (φ : R₀ ⟶ R₁) (M : pbcModules X R₁) :
    ((proEtaleRingModuleAdjunction g R₀ ((adicTowerInverseImage g).obj R₀)
      (Iso.refl _)).homEquiv ((pbcRestrict φ).obj M)
        ((pbcRestrict ((adicTowerInverseImage g).map φ)).obj
          ((proEtaleRingModulePullback g R₁ ((adicTowerInverseImage g).obj R₁)
            (Iso.refl _)).obj M)))
      ((proEtaleRingRestrictionPullbackInv g R₀ R₁ ((adicTowerInverseImage g).obj R₀)
        ((adicTowerInverseImage g).obj R₁) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).app M) =
      (pbcRestrict φ).map ((proEtaleRingModuleAdjunction g R₁
        ((adicTowerInverseImage g).obj R₁) (Iso.refl _)).unit.app M) ≫
      (proEtaleRingRestrictionDirectImage g R₀ R₁ ((adicTowerInverseImage g).obj R₀)
        ((adicTowerInverseImage g).obj R₁) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).hom.app
          ((proEtaleRingModulePullback g R₁ ((adicTowerInverseImage g).obj R₁)
            (Iso.refl _)).obj M) := by
  rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rfl

/-- The direct-image comparisons for restriction of scalars are compatible with
composition. -/
theorem restrictionDirectImage_comp {R₀ R₁ R₂ : Sheaf (ProEt.topology X) CommRingCat.{u + 1}}
    (φ : R₀ ⟶ R₁) (ψ : R₁ ⟶ R₂) (χ : R₀ ⟶ R₂) (h : φ ≫ ψ = χ)
    (Z : pbcModules Y ((adicTowerInverseImage g).obj R₂)) :
    (pbcRestrictComp φ ψ χ h).hom.app ((proEtaleRingModuleDirectImage g R₂
        ((adicTowerInverseImage g).obj R₂) (Iso.refl _)).obj Z) ≫
      (proEtaleRingRestrictionDirectImage g R₀ R₂ ((adicTowerInverseImage g).obj R₀)
        ((adicTowerInverseImage g).obj R₂) χ ((adicTowerInverseImage g).map χ) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).hom.app Z =
    (pbcRestrict φ).map ((proEtaleRingRestrictionDirectImage g R₁ R₂
        ((adicTowerInverseImage g).obj R₁) ((adicTowerInverseImage g).obj R₂) ψ
        ((adicTowerInverseImage g).map ψ) (Iso.refl _) (Iso.refl _)
        ((Category.id_comp _).trans (Category.comp_id _).symm)).hom.app Z) ≫
      (proEtaleRingRestrictionDirectImage g R₀ R₁ ((adicTowerInverseImage g).obj R₀)
        ((adicTowerInverseImage g).obj R₁) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).hom.app
          ((pbcRestrict ((adicTowerInverseImage g).map ψ)).obj Z) ≫
      (proEtaleRingModuleDirectImage g R₀ ((adicTowerInverseImage g).obj R₀) (Iso.refl _)).map
        ((pbcRestrictComp ((adicTowerInverseImage g).map φ) ((adicTowerInverseImage g).map ψ)
          ((adicTowerInverseImage g).map χ) (by rw [← Functor.map_comp, h])).hom.app Z) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  ext n
  have hd {S₀ S₁ : Sheaf (ProEt.topology X) CommRingCat.{u + 1}} (a : S₀ ⟶ S₁)
      (N : pbcModules Y ((adicTowerInverseImage g).obj S₁)) (W : X.ProEtᵒᵖ)
      (x : N.val.obj ((proEtaleBaseChange g).op.obj W)) :
      ((proEtaleRingRestrictionDirectImage g S₀ S₁ ((adicTowerInverseImage g).obj S₀)
        ((adicTowerInverseImage g).obj S₁) a ((adicTowerInverseImage g).map a) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).hom.app N).val.app
          W x = x :=
    (Classical.choose_spec (proEtaleRingRestrictionDirectImage_existsUnique g S₀ S₁ _ _ a
      ((adicTowerInverseImage g).map a) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp _).trans (Category.comp_id _).symm))).1 N W x
  have hX := (pbcRestrictComp_exists φ ψ χ h).exists.choose_spec
  have hY := (pbcRestrictComp_exists ((adicTowerInverseImage g).map φ)
    ((adicTowerInverseImage g).map ψ) ((adicTowerInverseImage g).map χ)
    (by rw [← Functor.map_comp, h])).exists.choose_spec
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  erw [hX, hd]
  symm
  erw [hd ψ Z W n]
  refine (hY Z _ _).trans ?_
  erw [hd]

/-- The strict comparisons of scalar restriction with inverse image are compatible with
composition. -/
@[reassoc]
theorem adicTowerRestrictionPullbackInv_comp
    {R₀ R₁ R₂ : Sheaf (ProEt.topology X) CommRingCat.{u + 1}}
    (φ : R₀ ⟶ R₁) (ψ : R₁ ⟶ R₂) (χ : R₀ ⟶ R₂) (h : φ ≫ ψ = χ) (M : pbcModules X R₂) :
    (proEtaleRingModulePullback g R₀ ((adicTowerInverseImage g).obj R₀) (Iso.refl _)).map
        ((pbcRestrictComp φ ψ χ h).hom.app M) ≫
      (proEtaleRingRestrictionPullbackInv g R₀ R₂ ((adicTowerInverseImage g).obj R₀)
        ((adicTowerInverseImage g).obj R₂) χ ((adicTowerInverseImage g).map χ) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).app M =
    (proEtaleRingRestrictionPullbackInv g R₀ R₁ ((adicTowerInverseImage g).obj R₀)
        ((adicTowerInverseImage g).obj R₁) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).app
          ((pbcRestrict ψ).obj M) ≫
      (pbcRestrict ((adicTowerInverseImage g).map φ)).map
        ((proEtaleRingRestrictionPullbackInv g R₁ R₂ ((adicTowerInverseImage g).obj R₁)
          ((adicTowerInverseImage g).obj R₂) ψ ((adicTowerInverseImage g).map ψ) (Iso.refl _)
          (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).app M) ≫
      (pbcRestrictComp ((adicTowerInverseImage g).map φ) ((adicTowerInverseImage g).map ψ)
        ((adicTowerInverseImage g).map χ) (by rw [← Functor.map_comp, h])).hom.app
          ((proEtaleRingModulePullback g R₂ ((adicTowerInverseImage g).obj R₂)
            (Iso.refl _)).obj M) := by
  apply ((proEtaleRingModuleAdjunction g R₀ ((adicTowerInverseImage g).obj R₀)
    (Iso.refl _)).homEquiv _ _).injective
  simp only [Functor.comp_obj]
  rw [Adjunction.homEquiv_naturality_left, restrictionPullbackInv_homEquiv,
    Adjunction.homEquiv_naturality_right, restrictionPullbackInv_homEquiv, Functor.map_comp]
  have hdn := (proEtaleRingRestrictionDirectImage g R₀ R₁ ((adicTowerInverseImage g).obj R₀)
    ((adicTowerInverseImage g).obj R₁) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
    (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).hom.naturality
      ((proEtaleRingRestrictionPullbackInv g R₁ R₂ ((adicTowerInverseImage g).obj R₁)
        ((adicTowerInverseImage g).obj R₂) ψ ((adicTowerInverseImage g).map ψ) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).app M)
  simp only [Category.assoc]
  erw [← reassoc_of% hdn]
  have hψ := restrictionPullbackInv_homEquiv g ψ M
  rw [Adjunction.homEquiv_unit] at hψ
  rw [← Functor.map_comp_assoc, hψ,
    ← (pbcRestrictComp φ ψ χ h).hom.naturality_assoc, Functor.comp_map, Functor.map_comp,
    Category.assoc]
  congr 1
  exact restrictionDirectImage_comp g φ ψ χ h _

/-- The inverse of the derived comparison of scalar restriction with inverse image, on a
localized complex, is the localized strict comparison. -/
@[reassoc]
theorem restrictionDerivedPullback_inv_app_Q
    {R₀ R₁ : Sheaf (ProEt.topology X) CommRingCat.{u + 1}} (φ : R₀ ⟶ R₁)
    (P : CochainComplex (pbcModules X R₁) ℤ) :
    (proEtaleRingRestrictionDerivedPullback g R₀ R₁ ((adicTowerInverseImage g).obj R₀)
        ((adicTowerInverseImage g).obj R₁) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.app
          (DerivedCategory.Q.obj P) ≫
      (pbcDerivedRestrict ((adicTowerInverseImage g).map φ)).map
        ((proEtaleRingModulePullback g R₁ ((adicTowerInverseImage g).obj R₁)
          (Iso.refl _)).mapDerivedCategoryFactors.hom.app P) ≫
      (pbcRestrict ((adicTowerInverseImage g).map φ)).mapDerivedCategoryFactors.hom.app
        (((proEtaleRingModulePullback g R₁ ((adicTowerInverseImage g).obj R₁)
          (Iso.refl _)).mapHomologicalComplex (.up ℤ)).obj P) =
    (adicTowerPullback g R₀).map ((pbcRestrict φ).mapDerivedCategoryFactors.hom.app P) ≫
      (proEtaleRingModulePullback g R₀ ((adicTowerInverseImage g).obj R₀)
        (Iso.refl _)).mapDerivedCategoryFactors.hom.app
          (((pbcRestrict φ).mapHomologicalComplex (.up ℤ)).obj P) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (proEtaleRingRestrictionPullbackInv g R₀ R₁ ((adicTowerInverseImage g).obj R₀)
          ((adicTowerInverseImage g).obj R₁) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
          (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)) (.up ℤ)).app P) := by
  rw [← cancel_mono (DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
    (Iso.refl (proEtaleRingModulePullback g R₁ ((adicTowerInverseImage g).obj R₁) (Iso.refl _) ⋙
      pbcRestrict ((adicTowerInverseImage g).map φ))) (.up ℤ)).hom.app P))]
  simp only [proEtaleRingRestrictionDerivedPullback, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, Category.assoc]
  erw [Functor.mapDerivedCategoryCompIso_fac]
  erw [mapDerivedCategoryNatIso_inv_fac]
  erw [Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp]
  congr 3

/-- The comparison of scalar restriction with exact inverse image is compatible with
composition of coefficient maps. -/
@[reassoc]
theorem restrictionDerivedPullback_comp {R S T : Sheaf (ProEt.topology X) CommRingCat.{u + 1}}
    (φ : R ⟶ S) (ψ : S ⟶ T) (χ : R ⟶ T) (h : φ ≫ ψ = χ)
    (N : DerivedCategory (pbcModules X T)) :
    (adicTowerPullback g R).map ((pbcDerivedRestrictComp φ ψ χ h).hom.app N) ≫
        (proEtaleRingRestrictionDerivedPullback g R T ((adicTowerInverseImage g).obj R)
          ((adicTowerInverseImage g).obj T) χ ((adicTowerInverseImage g).map χ) (Iso.refl _)
          (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.app N =
      (proEtaleRingRestrictionDerivedPullback g R S ((adicTowerInverseImage g).obj R)
          ((adicTowerInverseImage g).obj S) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
          (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.app
          ((pbcDerivedRestrict ψ).obj N) ≫
        (pbcDerivedRestrict ((adicTowerInverseImage g).map φ)).map
          ((proEtaleRingRestrictionDerivedPullback g S T ((adicTowerInverseImage g).obj S)
            ((adicTowerInverseImage g).obj T) ψ ((adicTowerInverseImage g).map ψ) (Iso.refl _)
            (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.app N) ≫
        (pbcDerivedRestrictComp ((adicTowerInverseImage g).map φ)
          ((adicTowerInverseImage g).map ψ) ((adicTowerInverseImage g).map χ)
          (by rw [← Functor.map_comp, h])).hom.app ((adicTowerPullback g T).obj N) := by
  have key : Functor.whiskerRight (pbcDerivedRestrictComp φ ψ χ h).hom
        (adicTowerPullback g R) ≫
      (proEtaleRingRestrictionDerivedPullback g R T ((adicTowerInverseImage g).obj R)
        ((adicTowerInverseImage g).obj T) χ ((adicTowerInverseImage g).map χ) (Iso.refl _)
        (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv =
      Functor.whiskerLeft (pbcDerivedRestrict ψ)
        (proEtaleRingRestrictionDerivedPullback g R S ((adicTowerInverseImage g).obj R)
          ((adicTowerInverseImage g).obj S) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
          (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv ≫
        Functor.whiskerRight
          (proEtaleRingRestrictionDerivedPullback g S T ((adicTowerInverseImage g).obj S)
            ((adicTowerInverseImage g).obj T) ψ ((adicTowerInverseImage g).map ψ) (Iso.refl _)
            (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv
          (pbcDerivedRestrict ((adicTowerInverseImage g).map φ)) ≫
        Functor.whiskerLeft (adicTowerPullback g T)
          (pbcDerivedRestrictComp ((adicTowerInverseImage g).map φ)
            ((adicTowerInverseImage g).map ψ) ((adicTowerInverseImage g).map χ)
            (by rw [← Functor.map_comp, h])).hom := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (pbcModules X T) (.up ℤ))
    intro P
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [← cancel_mono ((pbcDerivedRestrict ((adicTowerInverseImage g).map χ)).map
        ((proEtaleRingModulePullback g T ((adicTowerInverseImage g).obj T)
          (Iso.refl _)).mapDerivedCategoryFactors.hom.app P) ≫
      (pbcRestrict ((adicTowerInverseImage g).map χ)).mapDerivedCategoryFactors.hom.app
        (((proEtaleRingModulePullback g T ((adicTowerInverseImage g).obj T)
          (Iso.refl _)).mapHomologicalComplex (.up ℤ)).obj P))]
    simp only [Category.assoc]
    rw [restrictionDerivedPullback_inv_app_Q, ← Functor.map_comp_assoc,
      pbcDerivedRestrictComp_hom_app_Q φ ψ χ h P]
    simp only [Functor.map_comp, Category.assoc]
    erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
    have hr := (pbcDerivedRestrictComp ((adicTowerInverseImage g).map φ)
      ((adicTowerInverseImage g).map ψ) ((adicTowerInverseImage g).map χ)
      (by rw [← Functor.map_comp, h])).hom.naturality
        ((proEtaleRingModulePullback g T ((adicTowerInverseImage g).obj T)
          (Iso.refl _)).mapDerivedCategoryFactors.hom.app P)
    erw [← reassoc_of% hr]
    erw [pbcDerivedRestrictComp_hom_app_Q ((adicTowerInverseImage g).map φ)
      ((adicTowerInverseImage g).map ψ) ((adicTowerInverseImage g).map χ) _
      (((proEtaleRingModulePullback g T ((adicTowerInverseImage g).obj T)
        (Iso.refl _)).mapHomologicalComplex (.up ℤ)).obj P)]
    slice_rhs 2 4 => rw [← Functor.map_comp, ← Functor.map_comp,
      restrictionDerivedPullback_inv_app_Q]
    simp only [Functor.map_comp, Category.assoc]
    have hρ := (proEtaleRingRestrictionDerivedPullback g R S ((adicTowerInverseImage g).obj R)
      ((adicTowerInverseImage g).obj S) φ ((adicTowerInverseImage g).map φ) (Iso.refl _)
      (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)).inv.naturality
        ((pbcRestrict ψ).mapDerivedCategoryFactors.hom.app P)
    erw [← reassoc_of% hρ]
    erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
    erw [restrictionDerivedPullback_inv_app_Q_assoc]
    slice_lhs 4 5 => rw [← Functor.map_comp]
    slice_rhs 4 6 => rw [← Functor.map_comp, ← Functor.map_comp]
    congr 4
    apply HomologicalComplex.Hom.ext
    funext i
    exact adicTowerRestrictionPullbackInv_comp g φ ψ χ h (P.X i)
  exact congrArg (fun τ ↦ τ.app N) key


end AlgebraicGeometry.Scheme
