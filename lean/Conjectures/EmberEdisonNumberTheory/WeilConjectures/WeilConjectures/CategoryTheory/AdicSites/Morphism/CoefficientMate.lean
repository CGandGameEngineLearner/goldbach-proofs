/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientTensor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitShift
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientMateUnit
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Triangulated.Generators
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.HomotopyCategory.Devissage

/-!
# The projection mate in the coefficient variable

Source: Stacks Project, Tags 0B56 and 0944.

Fix a morphism of sites `f : V → U`, a commutative ring `A` and a complex `J` of `A`-module
sheaves on `U`. For a complex `N` of `A`-module sheaves on `V` we compare
`(f_* J) ⊗ N` with `Rf_*(J ⊗ f^* N)`. The comparison is the adjunct of
`f^*((f_* J) ⊗ N) ≅ (f^* f_* J) ⊗ f^* N ⟶ J ⊗ f^* N`, the last map being the counit.
Both sides are triangulated functors of `N` on the homotopy category, and the comparison
commutes with the shifts. When `J` is K-injective it is an isomorphism for `N` the structure
sheaf, hence for every bounded complex whose terms are direct summands of finite free
modules.

## Main definitions

- `Morphism.coefficientSource`: the functor `N ↦ (f_* J) ⊗ N`.
- `Morphism.coefficientTarget`: the functor `N ↦ Rf_*(J ⊗ f^* N)`.
- `Morphism.coefficientMate`: the projection map between them.

## Main statements

- `Morphism.coefficientMate_isIso_unit`: for `J` K-injective the projection map is an
  isomorphism at the structure sheaf.
- `Morphism.coefficientMate_isIso_of_bounded`: for `J` K-injective it is an isomorphism at
  every bounded complex whose terms are retracts of finite free modules.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.AdicSites

variable {V U : Site.{u}} (f : Morphism V U) (A : Type u) [CommRing A]
  (J : CochainComplex (U.modules A) ℤ)

/-- The source `N ↦ (f_* J) ⊗ N` of the projection map in the coefficient variable. -/
abbrev Morphism.coefficientSource :
    HomotopyCategory (V.modules A) (.up ℤ) ⥤ V.derived A :=
  (V.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj
    (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ⋙ DerivedCategory.Qh

/-- The functor `N ↦ J ⊗ f^* N`, before direct image. -/
abbrev Morphism.coefficientPulled :
    HomotopyCategory (V.modules A) (.up ℤ) ⥤ U.derived A :=
  (f.modulePull A).mapHomotopyCategory (.up ℤ) ⋙
    (U.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj J) ⋙ DerivedCategory.Qh

/-- The target `N ↦ Rf_*(J ⊗ f^* N)` of the projection map in the coefficient variable. -/
abbrev Morphism.coefficientTarget :
    HomotopyCategory (V.modules A) (.up ℤ) ⥤ V.derived A :=
  f.coefficientPulled A J ⋙ f.push A

/-- The counit `f^* f_* J ⟶ J` of the module adjunction, on complexes. -/
abbrev Morphism.complexCounit :
    ((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj
        (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J) ⟶ J :=
  (NatTrans.mapHomologicalComplex (f.moduleAdjunction A).counit (.up ℤ)).app J

/-- The adjunct `f^*((f_* J) ⊗ N) ≅ (f^* f_* J) ⊗ f^* N ⟶ J ⊗ f^* N` of the projection map. -/
def Morphism.coefficientMateAdjunct :
    f.coefficientSource A J ⋙ f.pull A ⟶ f.coefficientPulled A J :=
  Functor.whiskerLeft ((V.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj
      (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)))
      (f.modulePull A).mapDerivedCategoryFactorsh.hom ≫
    Functor.whiskerRight (f.homotopyTensorPullIso A
      (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom DerivedCategory.Qh ≫
    Functor.whiskerLeft ((f.modulePull A).mapHomotopyCategory (.up ℤ))
      (Functor.whiskerRight ((U.homotopyTensor A).map
        ((HomotopyCategory.quotient _ _).map (f.complexCounit A J))) DerivedCategory.Qh)

/-- The projection map `(f_* J) ⊗ N ⟶ Rf_*(J ⊗ f^* N)`, natural in `N`: the adjunct of
`Morphism.coefficientMateAdjunct` under `f^* ⊣ Rf_*`. -/
def Morphism.coefficientMate : f.coefficientSource A J ⟶ f.coefficientTarget A J :=
  Functor.whiskerLeft (f.coefficientSource A J) (f.adj A).unit ≫
    Functor.whiskerRight (f.coefficientMateAdjunct A J) (f.push A)

theorem Morphism.coefficientMate_app (N : HomotopyCategory (V.modules A) (.up ℤ)) :
    (f.coefficientMate A J).app N =
      ((f.adj A).homEquiv _ _) ((f.coefficientMateAdjunct A J).app N) := by
  rw [Adjunction.homEquiv_unit]
  rfl

instance Morphism.coefficientSource_isTriangulated :
    (f.coefficientSource A J).IsTriangulated := by
  infer_instance

instance Morphism.coefficientTarget_isTriangulated :
    (f.coefficientTarget A J).IsTriangulated := by
  infer_instance

/-- The adjunct of the projection map, written with explicit associators, is the composite of
natural transformations commuting with the shifts. -/
theorem Morphism.coefficientMateAdjunct_eq :
    f.coefficientMateAdjunct A J =
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft ((V.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj
        (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)))
        (f.modulePull A).mapDerivedCategoryFactorsh.hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (f.homotopyTensorPullIso A
        (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom DerivedCategory.Qh ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft ((f.modulePull A).mapHomotopyCategory (.up ℤ))
        (Functor.whiskerRight ((U.homotopyTensor A).map
          ((HomotopyCategory.quotient _ _).map (f.complexCounit A J))) DerivedCategory.Qh) := by
  ext N
  simp [coefficientMateAdjunct]

instance Morphism.coefficientMateAdjunct_commShift :
    NatTrans.CommShift (f.coefficientMateAdjunct A J) ℤ := by
  rw [coefficientMateAdjunct_eq]
  infer_instance

/-- The projection map, written with explicit unitors and associators. -/
theorem Morphism.coefficientMate_eq :
    f.coefficientMate A J =
      (Functor.rightUnitor _).inv ≫
      Functor.whiskerLeft (f.coefficientSource A J) (f.adj A).unit ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (f.coefficientMateAdjunct A J) (f.push A) := by
  ext N
  simp [coefficientMate]

instance Morphism.coefficientMate_commShift :
    NatTrans.CommShift (f.coefficientMate A J) ℤ := by
  have : NatTrans.CommShift (f.adj A).unit ℤ := by
    dsimp only [Morphism.adj]
    infer_instance
  rw [coefficientMate_eq]
  infer_instance

/-- For `J` K-injective, the projection map is an isomorphism at the structure sheaf. -/
theorem Morphism.coefficientMate_isIso_unit [J.IsKInjective] :
    IsIso ((f.coefficientMate A J).app
      ((HomotopyCategory.singleFunctor (V.modules A) 0).obj
        (SheafOfModules.unit _))) := by
  have hN : (HomotopyCategory.singleFunctor (V.modules A) 0).obj (SheafOfModules.unit _) =
      (HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single (V.modules A) (.up ℤ) 0).obj
          (SheafOfModules.unit _)) := rfl
  have hE : (f.coefficientMateAdjunct A J).app ((HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single (V.modules A) (.up ℤ) 0).obj
          (SheafOfModules.unit _))) ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
        (f.complexTensorPullUnitIso A J).hom) =
      (f.pull A).map (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
        (V.complexTensorUnitIso A
          (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom)) ≫
      (f.modulePull A).mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient _ _).obj
        (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ≫
      DerivedCategory.Qh.map (((f.moduleAdjunction A).mapHomotopyCategory (.up ℤ)).counit.app
        ((HomotopyCategory.quotient _ _).obj J)) := by
    have hK : (f.homotopyTensorPullIso A
          (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom.app
          ((HomotopyCategory.quotient _ _).obj
            ((HomologicalComplex.single (V.modules A) (.up ℤ) 0).obj
              (SheafOfModules.unit _))) ≫
        ((U.homotopyTensor A).map ((HomotopyCategory.quotient _ _).map (f.complexCounit A J))).app
          (((f.modulePull A).mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient _ _).obj
            ((HomologicalComplex.single (V.modules A) (.up ℤ) 0).obj
              (SheafOfModules.unit _)))) ≫
        (HomotopyCategory.quotient _ _).map (f.complexTensorPullUnitIso A J).hom =
        ((f.modulePull A).mapHomotopyCategory (.up ℤ)).map ((HomotopyCategory.quotient _ _).map
          (V.complexTensorUnitIso A
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom) ≫
        ((f.moduleAdjunction A).mapHomotopyCategory (.up ℤ)).counit.app
          ((HomotopyCategory.quotient _ _).obj J) := by
      rw [Adjunction.mapHomotopyCategory_counit_app_quotient]
      exact f.homotopyTensorPullIso_unit_comp A _ (f.complexCounit A J)
    simp only [coefficientMateAdjunct, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Category.assoc]
    have key : DerivedCategory.Qh.map ((f.homotopyTensorPullIso A
          (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom.app
          ((HomotopyCategory.quotient _ _).obj
            ((HomologicalComplex.single (V.modules A) (.up ℤ) 0).obj
              (SheafOfModules.unit _)))) ≫
        DerivedCategory.Qh.map (((U.homotopyTensor A).map
          ((HomotopyCategory.quotient _ _).map (f.complexCounit A J))).app
          (((f.modulePull A).mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient _ _).obj
            ((HomologicalComplex.single (V.modules A) (.up ℤ) 0).obj
              (SheafOfModules.unit _))))) ≫
        DerivedCategory.Qh.map
          ((HomotopyCategory.quotient _ _).map (f.complexTensorPullUnitIso A J).hom) =
        DerivedCategory.Qh.map (((f.modulePull A).mapHomotopyCategory (.up ℤ)).map
          ((HomotopyCategory.quotient _ _).map (V.complexTensorUnitIso A
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom)) ≫
        DerivedCategory.Qh.map (((f.moduleAdjunction A).mapHomotopyCategory (.up ℤ)).counit.app
          ((HomotopyCategory.quotient _ _).obj J)) := by
      exact ((DerivedCategory.Qh.map_comp _ _).trans
        (congrArg (DerivedCategory.Qh.map _ ≫ ·) (DerivedCategory.Qh.map_comp _ _))).symm.trans
        ((congrArg DerivedCategory.Qh.map hK).trans (DerivedCategory.Qh.map_comp _ _))
    refine (congrArg (fun φ ↦ (f.modulePull A).mapDerivedCategoryFactorsh.hom.app _ ≫ φ)
      key).trans ?_
    exact ((f.modulePull A).mapDerivedCategoryFactorsh.hom.naturality_assoc _ _).symm
  rw [hN]
  have w : (f.coefficientMate A J).app ((HomotopyCategory.quotient _ _).obj
        ((HomologicalComplex.single (V.modules A) (.up ℤ) 0).obj
          (SheafOfModules.unit _))) ≫
      (f.push A).map (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ _).map (f.complexTensorPullUnitIso A J).hom)) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
        (V.complexTensorUnitIso A
          (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom) ≫
      (f.modulePush A).rightDerivedFunctorUnit.app ((HomotopyCategory.quotient _ _).obj J) := by
    rw [coefficientMate_app, ← Adjunction.homEquiv_naturality_right, hE]
    refine (Adjunction.homEquiv_naturality_left _ _ _).trans ?_
    rw [Morphism.adj]
    congr 1
    exact Adjunction.mapDerivedCategoryRightDerivedAdjunction_homEquiv_counit _ _
  have h₃ : IsIso ((f.push A).map (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient _ _).map (f.complexTensorPullUnitIso A J).hom))) :=
    Functor.map_isIso _ _
  have h₄ : IsIso ((f.modulePush A).rightDerivedFunctorUnit.app
      ((HomotopyCategory.quotient _ _).obj J)) := inferInstance
  have h₅ : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
      (V.complexTensorUnitIso A (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)).hom)) :=
    inferInstance
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ h₃ (@IsIso.comp_isIso _ _ _ _ _ _ _ h₅ h₄) w

/-- For `J` K-injective, the projection map is an isomorphism at every bounded complex whose
terms are retracts of finite free modules. -/
theorem Morphism.coefficientMate_isIso_of_bounded [J.IsKInjective]
    (N : CochainComplex (V.modules A) ℤ) (a b : ℤ) [N.IsStrictlyGE a] [N.IsStrictlyLE b]
    (hN : ∀ q : ℤ, ∃ m : ℕ, Nonempty (Retract (N.X q)
      (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (V.ring A))))) :
    IsIso ((f.coefficientMate A J).app ((HomotopyCategory.quotient _ _).obj N)) := by
  have hU := f.coefficientMate_isIso_unit A J
  apply HomotopyCategory.mem_subcategory_of_strictly_bounded (f.coefficientMate A J).isoLocus
    N a b
  intro n _ _
  obtain ⟨m, ⟨r⟩⟩ := hN n
  refine (f.coefficientMate A J).isoLocus.prop_of_retract
    (r.map (HomotopyCategory.singleFunctor _ 0)) ?_
  exact ObjectProperty.prop_of_isLimit _ (isLimitOfPreserves (HomotopyCategory.singleFunctor _ 0)
    (limit.isLimit _)) (fun _ ↦ hU)

end CategoryTheory.AdicSites
