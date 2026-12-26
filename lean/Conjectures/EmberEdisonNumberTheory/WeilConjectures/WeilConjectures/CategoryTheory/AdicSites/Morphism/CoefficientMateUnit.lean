/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientTensor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitShift

/-!
# Auxiliary computations for the projection mate at the structure sheaf

Source: Stacks Project, Tag 0B56.

This file collects the ingredients used to show that the projection map in the coefficient
variable (`WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientMate`) is an
isomorphism at the structure sheaf `𝒪[0]`.

## Main definitions

- `Site.complexTensorUnitIso`: the right unitor `Tot(Y ⊗ 𝒪[0]) ≅ Y` on complexes.
- `Morphism.complexTensorPullUnitIso`: the isomorphism `Tot(Y ⊗ f^*(𝒪[0])) ≅ Y`.

## Main statements

- `Adjunction.mapDerivedCategoryRightDerivedAdjunction_homEquiv_counit`: the adjunct under the
  derived adjunction `L.mapDerivedCategory ⊣ R.rightDerivedFunctor` of the counit is the unit
  of the right derived functor.
- `Morphism.complexTensorPullIso_unit`: the total tensor comparison
  `f^*(X ⊗ 𝒪[0]) ≅ f^*X ⊗ f^*(𝒪[0])` is compatible with the right unitors.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian HomologicalComplex

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L] (adj : L ⊣ R)

/-- The derived adjunction sends the image of a morphism `L Z ⟶ Y` of homotopy categories to
the image of its adjunct followed by the unit of the right derived functor. -/
theorem mapDerivedCategoryRightDerivedAdjunction_homEquiv_factorsh
    (Z : HomotopyCategory C (.up ℤ)) (Y : HomotopyCategory D (.up ℤ))
    (g : (L.mapHomotopyCategory (.up ℤ)).obj Z ⟶ Y) :
    adj.mapDerivedCategoryRightDerivedAdjunction.homEquiv _ _
        (L.mapDerivedCategoryFactorsh.hom.app Z ≫ DerivedCategory.Qh.map g) =
      DerivedCategory.Qh.map ((adj.mapHomotopyCategory (.up ℤ)).homEquiv _ _ g) ≫
        R.rightDerivedFunctorUnit.app Y := by
  have h := (adj.mapHomotopyCategory (.up ℤ)).derivedη_fac_app
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) L.mapDerivedCategoryFactorsh.hom
    R.rightDerivedFunctorUnit Z
  have h' := R.rightDerivedFunctorUnit.naturality g
  rw [homEquiv_unit, Functor.map_comp, homEquiv_unit, Functor.map_comp, Category.assoc]
  erw [reassoc_of% h]
  erw [← h']
  rfl

/-- The derived adjunction sends the image of the counit of the homotopy-category adjunction at
`Y` to the unit of the right derived functor at `Y`. -/
theorem mapDerivedCategoryRightDerivedAdjunction_homEquiv_counit
    (Y : HomotopyCategory D (.up ℤ)) :
    adj.mapDerivedCategoryRightDerivedAdjunction.homEquiv _ _
        (L.mapDerivedCategoryFactorsh.hom.app ((R.mapHomotopyCategory (.up ℤ)).obj Y) ≫
          DerivedCategory.Qh.map ((adj.mapHomotopyCategory (.up ℤ)).counit.app Y)) =
      R.rightDerivedFunctorUnit.app Y := by
  rw [mapDerivedCategoryRightDerivedAdjunction_homEquiv_factorsh, homEquiv_unit,
    right_triangle_components, Functor.map_id, Category.id_comp]
  rfl

end CategoryTheory.Adjunction

namespace CategoryTheory.AdicSites

variable (T : Site.{u}) (A : Type u) [CommRing A]

/-- The right unitor `M ⊗ 𝒪 ≅ M` of the sheaf tensor product, natural in `M`. -/
def Site.tensorUnitIso :
    (T.tensor A).flip.obj (SheafOfModules.unit _) ≅ 𝟭 (T.modules A) :=
  NatIso.ofComponents (fun M ↦ (SheafOfModules.monoidalCategory (T.ring A)).rightUnitor M)
    (fun φ ↦ by
      let := SheafOfModules.monoidalCategory (T.ring A)
      simp only [Functor.flip_obj_map, Functor.id_map]
      exact MonoidalCategory.rightUnitor_naturality φ)

/-- The components of `Site.tensorUnitIso` are the right unitors. -/
theorem Site.tensorUnitIso_hom_app (M : T.modules A) :
    (T.tensorUnitIso A).hom.app M =
      ((SheafOfModules.monoidalCategory (T.ring A)).rightUnitor M).hom := rfl

/-- The inverse components of `Site.tensorUnitIso` are the inverse right unitors. -/
theorem Site.tensorUnitIso_inv_app (M : T.modules A) :
    (T.tensorUnitIso A).inv.app M =
      ((SheafOfModules.monoidalCategory (T.ring A)).rightUnitor M).inv := rfl

/-- The isomorphism `Tot(Y ⊗ 𝒪[0]) ≅ Y`, natural in the complex `Y`. -/
def Site.complexTensorUnitNatIso :
    (T.tensor A).map₂CochainComplex.flip.obj
        ((single (T.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _)) ≅ 𝟭 _ :=
  CochainComplex.map₂HomologicalComplexFlipObjSingleIso (T.tensor A) _ ≪≫
    NatIso.mapHomologicalComplex (T.tensorUnitIso A) (.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso _ _

/-- The isomorphism `Tot(Y ⊗ 𝒪[0]) ≅ Y` for a complex `Y` of `A`-module sheaves. -/
def Site.complexTensorUnitIso (Y : CochainComplex (T.modules A) ℤ) :
    ((T.tensor A).map₂CochainComplex.obj Y).obj
        ((single (T.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _)) ≅ Y :=
  (T.complexTensorUnitNatIso A).app Y

/-- The inclusion of the summand `Y^p ⊗ Z^q` into `Tot(Y ⊗ Z)^n`, with target written through
the bifunctor `Functor.map₂CochainComplex`. -/
def Site.ιTensor (Y Z : CochainComplex (T.modules A) ℤ) (p q n : ℤ) (h : p + q = n) :
    ((T.tensor A).obj (Y.X p)).obj (Z.X q) ⟶
      (((T.tensor A).map₂CochainComplex.obj Y).obj Z).X n :=
  CochainComplex.ιMapBifunctor Y Z (T.tensor A) p q n h

/-- The inclusions of summands are natural in the second variable. -/
@[reassoc]
theorem Site.ιTensor_map (Y : CochainComplex (T.modules A) ℤ)
    {Z Z' : CochainComplex (T.modules A) ℤ} (φ : Z ⟶ Z') (p q n : ℤ) (h : p + q = n) :
    T.ιTensor A Y Z p q n h ≫ (((T.tensor A).map₂CochainComplex.obj Y).map φ).f n =
      ((T.tensor A).obj (Y.X p)).map (φ.f q) ≫ T.ιTensor A Y Z' p q n h := by
  have := HomologicalComplex.ι_mapBifunctorMap (𝟙 Y) φ (T.tensor A) (.up ℤ) p q n h
  simp only [id_f, Functor.map_id, NatTrans.id_app, Category.id_comp] at this
  exact this

/-- On the summand `Y^n ⊗ 𝒪[0]^0`, `Tot(Y ⊗ 𝒪[0]) ≅ Y` is the right unitor. -/
@[reassoc]
theorem Site.ιTensor_complexTensorUnitIso_hom (Y : CochainComplex (T.modules A) ℤ) (n : ℤ) :
    T.ιTensor A Y ((single (T.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _)) n 0 n
        (add_zero n) ≫ (T.complexTensorUnitIso A Y).hom.f n =
      ((T.tensor A).obj (Y.X n)).map (singleObjXSelf (.up ℤ) 0 (SheafOfModules.unit _)).hom ≫
        (T.tensorUnitIso A).hom.app (Y.X n) := by
  have h : HomologicalComplex.ιMapBifunctor Y
      ((single (T.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _)) (T.tensor A) (.up ℤ)
        n 0 n (by simp) ≫
      (CochainComplex.mapBifunctorSingle₂Iso (T.tensor A) _ Y).hom.f n ≫ 𝟙 _ ≫
        (T.tensorUnitIso A).hom.app (Y.X n) =
      ((T.tensor A).obj (Y.X n)).map (singleObjXSelf (.up ℤ) 0 (SheafOfModules.unit _)).hom ≫
        (T.tensorUnitIso A).hom.app (Y.X n) := by
    simp [CochainComplex.mapBifunctorSingle₂Iso_hom, CochainComplex.mapBifunctorSingle₁Iso,
      CochainComplex.mapBifunctorSingle₁XIso]
    rfl
  exact h

/-- The inverse of `Tot(Y ⊗ 𝒪[0]) ≅ Y` in degree `n`. -/
theorem Site.complexTensorUnitIso_inv_f (Y : CochainComplex (T.modules A) ℤ) (n : ℤ) :
    (T.complexTensorUnitIso A Y).inv.f n =
      (T.tensorUnitIso A).inv.app (Y.X n) ≫ ((T.tensor A).obj (Y.X n)).map
          (singleObjXSelf (.up ℤ) 0 (SheafOfModules.unit _)).inv ≫
        T.ιTensor A Y ((single (T.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _)) n 0 n
          (add_zero n) := by
  refine (((HomologicalComplex.eval _ _ n).mapIso
    (T.complexTensorUnitIso A Y)).comp_hom_eq_id.1 ?_).symm
  rw [Functor.mapIso_hom, HomologicalComplex.eval_map, Category.assoc, Category.assoc,
    Site.ιTensor_complexTensorUnitIso_hom, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
  rfl

/-- The isomorphism `Tot(Y ⊗ 𝒪[0]) ≅ Y` is natural in `Y`. -/
theorem Site.complexTensorUnitIso_hom_naturality {Y Y' : CochainComplex (T.modules A) ℤ}
    (g : Y ⟶ Y') :
    ((T.tensor A).map₂CochainComplex.map g).app _ ≫ (T.complexTensorUnitIso A Y').hom =
      (T.complexTensorUnitIso A Y).hom ≫ g := by
  exact (T.complexTensorUnitNatIso A).hom.naturality g

variable {V U : Site.{u}} (f : Morphism V U)

/-- The isomorphism `f^*(𝒪[0]) ≅ 𝒪[0]` of complexes. -/
def Morphism.singleUnitPullIso :
    ((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj
        ((single (V.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _)) ≅
      (single (U.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _) :=
  (singleMapHomologicalComplex (f.modulePull A) (.up ℤ) 0).app _ ≪≫
    (single (U.modules A) (.up ℤ) 0).mapIso (f.unitPullIso A)

/-- The isomorphism `Tot(Y ⊗ f^*(𝒪[0])) ≅ Y` for a complex `Y` of module sheaves on `U`. -/
def Morphism.complexTensorPullUnitIso (Y : CochainComplex (U.modules A) ℤ) :
    ((U.tensor A).map₂CochainComplex.obj Y).obj
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj
        ((single (V.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _))) ≅ Y :=
  ((U.tensor A).map₂CochainComplex.obj Y).mapIso (f.singleUnitPullIso A) ≪≫
    U.complexTensorUnitIso A Y

/-- In degree `0`, `f^*(𝒪[0]) ≅ 𝒪[0]` is `f^* 𝒪 ≅ 𝒪`. -/
theorem Morphism.singleUnitPullIso_hom_f :
    (f.singleUnitPullIso A).hom.f 0 ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (SheafOfModules.unit _)).hom =
      (f.modulePull A).map
          (singleObjXSelf (.up ℤ) 0 (SheafOfModules.unit _)).hom ≫
        (f.unitPullIso A).hom := by
  simp [singleUnitPullIso, singleMapHomologicalComplex_hom_app_self, single_map_f_self]

/-- The isomorphism `Tot(Y ⊗ f^*(𝒪[0])) ≅ Y` is natural in `Y`. -/
theorem Morphism.complexTensorPullUnitIso_hom_naturality
    {Y Y' : CochainComplex (U.modules A) ℤ} (g : Y ⟶ Y') :
    ((U.tensor A).map₂CochainComplex.map g).app _ ≫ (f.complexTensorPullUnitIso A Y').hom =
      (f.complexTensorPullUnitIso A Y).hom ≫ g := by
  have h := ((U.tensor A).map₂CochainComplex.map g).naturality (f.singleUnitPullIso A).hom
  simp only [complexTensorPullUnitIso]
  erw [← reassoc_of% h, U.complexTensorUnitIso_hom_naturality A g]
  rfl

/-- `Morphism.ι_complexTensorPullIso_hom` with summand inclusions written by `Site.ιTensor`. -/
@[reassoc]
theorem Morphism.ιTensor_complexTensorPullIso_hom (X N : CochainComplex (V.modules A) ℤ)
    (p q n : ℤ) (h : p + q = n) :
    (f.modulePull A).map (V.ιTensor A X N p q n h) ≫
        ((f.complexTensorPullIso A X).hom.app N).f n =
      (f.tensorPullIso A (X.X p) (N.X q)).hom ≫
        U.ιTensor A (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X)
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N) p q n h :=
  f.ι_complexTensorPullIso_hom A X N p q n h

/-- The tensor comparison is natural with respect to an isomorphism in the second variable. -/
@[reassoc]
theorem Morphism.tensorPullIso_map_iso (M : V.modules A) {N N' : V.modules A}
    (e : N ≅ N') :
    (f.modulePull A).map (((V.tensor A).obj M).map e.inv) ≫
      (f.tensorPullIso A M N).hom ≫ ((U.tensor A).obj ((f.modulePull A).obj M)).map
        ((f.modulePull A).map e.hom) =
      (f.tensorPullIso A M N').hom := by
  have h := f.tensorPullIso_naturality A (𝟙 M) e.hom
  simp only [Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  rw [← h, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
    Functor.map_id, Category.id_comp]

theorem Morphism.complexTensorPullIso_unit (X : CochainComplex (V.modules A) ℤ) :
    (f.complexTensorPullIso A X).hom.app
        ((single (V.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _)) ≫
        (f.complexTensorPullUnitIso A _).hom =
      ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map (V.complexTensorUnitIso A X).hom := by
  ext n : 1
  have key : (f.modulePull A).map ((V.complexTensorUnitIso A X).inv.f n) ≫
      ((f.complexTensorPullIso A X).hom.app
        ((single (V.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _))).f n ≫
        (f.complexTensorPullUnitIso A _).hom.f n = 𝟙 _ := by
    rw [V.complexTensorUnitIso_inv_f, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, ιTensor_complexTensorPullIso_hom_assoc, complexTensorPullUnitIso,
      Iso.trans_hom, comp_f, Functor.mapIso_hom, U.ιTensor_map_assoc,
      U.ιTensor_complexTensorUnitIso_hom, ← ((U.tensor A).obj _).map_comp_assoc,
      singleUnitPullIso_hom_f, Functor.map_comp_assoc]
    dsimp only [Functor.mapHomologicalComplex_obj_X]
    rw [tensorPullIso_map_iso_assoc]
    rw [Site.tensorUnitIso_hom_app, Site.tensorUnitIso_inv_app,
      tensorPullIso_unit, ← Functor.map_comp, Iso.inv_hom_id,
      Functor.map_id]
  refine ((Iso.inv_comp_eq ((f.modulePull A).mapIso ((HomologicalComplex.eval _ _ n).mapIso
    (V.complexTensorUnitIso A X)))).1 key).trans ?_
  exact Category.comp_id _

/-- For a chain map `g : f^*X ⟶ Y`, the composite
`f^*(X ⊗ 𝒪[0]) ≅ f^*X ⊗ f^*(𝒪[0]) ⟶
Y ⊗ f^*(𝒪[0]) ≅ Y` is `f^*(X ⊗ 𝒪[0]) ≅ f^*X ⟶ Y`. -/
theorem Morphism.complexTensorPullIso_unit_comp (X : CochainComplex (V.modules A) ℤ)
    {Y : CochainComplex (U.modules A) ℤ}
    (g : ((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X ⟶ Y) :
    (f.complexTensorPullIso A X).hom.app
        ((single (V.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _)) ≫
      ((U.tensor A).map₂CochainComplex.map g).app _ ≫ (f.complexTensorPullUnitIso A Y).hom =
      ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map (V.complexTensorUnitIso A X).hom ≫
        g := by
  rw [complexTensorPullUnitIso_hom_naturality, ← Category.assoc, complexTensorPullIso_unit]

/-- The homotopy-category version of `Morphism.complexTensorPullIso_unit_comp`. -/
theorem Morphism.homotopyTensorPullIso_unit_comp (X : CochainComplex (V.modules A) ℤ)
    {Y : CochainComplex (U.modules A) ℤ}
    (g : ((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj X ⟶ Y) :
    (f.homotopyTensorPullIso A X).hom.app ((HomotopyCategory.quotient _ _).obj
        ((single (V.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _))) ≫
      ((U.homotopyTensor A).map ((HomotopyCategory.quotient _ _).map g)).app
        (((f.modulePull A).mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient _ _).obj
          ((single (V.modules A) (.up ℤ) 0).obj (SheafOfModules.unit _)))) ≫
      (HomotopyCategory.quotient _ _).map (f.complexTensorPullUnitIso A Y).hom =
      ((f.modulePull A).mapHomotopyCategory (.up ℤ)).map
        ((HomotopyCategory.quotient _ _).map (V.complexTensorUnitIso A X).hom) ≫
        (HomotopyCategory.quotient _ _).map g := by
  rw [homotopyTensorPullIso_hom_app]
  have h := congrArg (HomotopyCategory.quotient _ _).map (f.complexTensorPullIso_unit_comp A X g)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
  exact h

end CategoryTheory.AdicSites
