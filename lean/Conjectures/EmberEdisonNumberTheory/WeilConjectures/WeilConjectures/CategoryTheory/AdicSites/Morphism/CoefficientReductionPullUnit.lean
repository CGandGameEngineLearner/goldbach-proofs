/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientReduction
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ConstantScalarTensorModel
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.FreeComparisonMapDerivedCategory
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.TwistedActionTensorRestriction

/-!
# The quotient unit and the reduction identification

Source: Stacks Project, Tags 03EK and 06YY.

For a small site `T`, the identification `M ⊗ A/I^(n+1) ≅ res(change M)` of
`Site.tensorQuotientIso` sends `m ⊗ 1` to `1 ⊗ m`: precomposed with the quotient map
`A ⟶ A/I^(n+1)` it is the unit of finite scalar extension. We also record two general facts
about derived functors of exact functors and total complexes with a single complex.

## Main definitions

- `Site.quotientUnit`: the quotient map `A ⟶ A/I^(n+1)` of modules.
- `Site.quotientModuleIso`: `A/I^(n+1) ≅ res(change A)`.

## Main statements

- `Site.tensorQuotientIso_unit`: compatibility of `Site.tensorQuotientIso` with the units.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

section


variable {C₁ C₂ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
  [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄] [HasDerivedCategory C₁]
  [HasDerivedCategory C₂] [HasDerivedCategory C₃] [HasDerivedCategory C₄]
  (R₁ : C₁ ⥤ C₂) (L : C₂ ⥤ C₃) (L' : C₁ ⥤ C₄) (R₂ : C₄ ⥤ C₃)
  [R₁.Additive] [L.Additive] [L'.Additive] [R₂.Additive]
  [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
  [PreservesFiniteLimits R₂] [PreservesFiniteColimits R₂]

/-- The derived square induced by a square of exact functors is computed termwise on
complexes. -/
theorem CategoryTheory.Functor.mapDerivedCategorySquare_hom_app_Q
    (e : R₁ ⋙ L ≅ L' ⋙ R₂) (K : CochainComplex C₁ ℤ) :
    L.mapDerivedCategory.map (R₁.mapDerivedCategoryFactors.inv.app K) ≫
      (Functor.mapDerivedCategoryCompIso R₁ L ≪≫ Functor.mapDerivedCategoryNatIso e ≪≫
        (Functor.mapDerivedCategoryCompIso L' R₂).symm).hom.app (DerivedCategory.Q.obj K) ≫
      R₂.mapDerivedCategory.map (L'.mapDerivedCategoryFactors.hom.app K) =
    L.mapDerivedCategoryFactors.hom.app ((R₁.mapHomologicalComplex _).obj K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K) ≫
      R₂.mapDerivedCategoryFactors.inv.app ((L'.mapHomologicalComplex _).obj K) := by
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_inv_app_Q, Functor.mapDerivedCategoryCompIso_hom_app_Q,
    Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app_assoc, Functor.mapDerivedCategoryNatIso_fac_assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  erw [Functor.map_id, Functor.map_id, Functor.map_id]
  erw [Category.id_comp, Category.comp_id, Category.id_comp]

end

section

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D] [HasZeroObject D]
  [HasZeroObject C₂] (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms]
  [∀ X₁ : C₁, (F.obj X₁).PreservesZeroMorphisms]

/-- On the summand `K^p ⊗ X[0]^0`, the identification `K ⊗ X[0] ≅ K ⊗ X` is induced by
`X[0]^0 ≅ X`. -/
@[reassoc]
theorem CochainComplex.ι_mapBifunctorSingle₂Iso_hom_f (X₂ : C₂) (K₁ : CochainComplex C₁ ℤ)
    (p : ℤ) (h : p + 0 = p) :
    HomologicalComplex.ιMapBifunctor K₁ ((HomologicalComplex.single C₂ (.up ℤ) 0).obj X₂) F
        (.up ℤ) p 0 p h ≫ (CochainComplex.mapBifunctorSingle₂Iso F X₂ K₁).hom.f p =
      (F.obj (K₁.X p)).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X₂).hom := by
  have hi := CochainComplex.mapBifunctorSingle₂Iso_inv_f F X₂ K₁ p
  rw [← cancel_epi ((F.obj (K₁.X p)).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X₂).inv),
    ← Category.assoc, ← hi, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]
  rfl

end

namespace CategoryTheory.AdicSites

variable (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)

/-- The quotient map `A ⟶ A/I^(n+1)` of modules over the constant sheaf `A`. -/
def Site.quotientUnit :
    SheafOfModules.unit _ ⟶ T.quotientModule A I n :=
  (T.finiteModuleAdjunction A I n).unit.app _ ≫
    (ConstantCompletion.ScalarTensorComparison.scalarUnitIso T.topology
      (ConstantCompletion.quotient T.topology A I n)).inv

/-- On sections, the unit of finite scalar extension is the insertion `m ↦ 1 ⊗ m`. -/
theorem Site.finiteModuleAdjunction_unit_app_apply (M : T.modules A) (V : T.objectsᵒᵖ)
    (m : M.val.obj V) :
    ((T.finiteModuleAdjunction A I n).unit.app M).val.app V m =
      ConstantCompletion.tensorSection (ConstantCompletion.quotient T.topology A I n) M V 1 m := by
  have h := congrArg (fun g ↦ g.hom.app V m) (finiteModuleAdjunction_unit_underlying T A I n M)
  exact h.trans ((ConstantCompletion.insertion_existsUnique _ M).exists.choose_spec V m)

/-- The quotient map sends `1` to `1`. -/
theorem Site.quotientUnit_one (V : T.objectsᵒᵖ) :
    (T.quotientUnit A I n).val.app V (1 : (T.ring A).obj.obj V) =
      (1 : (ConstantCompletion.finite T.topology A I n).obj.obj V) := by
  have h1 := T.finiteModuleAdjunction_unit_app_apply A I n (SheafOfModules.unit _) V
    (1 : (T.ring A).obj.obj V)
  have h2 := ConstantCompletion.ScalarTensorComparison.scalarUnitIso_pure T.topology
    (ConstantCompletion.quotient T.topology A I n) V 1
  have h3 := congrArg
    (fun g ↦ g.val.app V (1 : (ConstantCompletion.finite T.topology A I n).obj.obj V))
    (ConstantCompletion.ScalarTensorComparison.scalarUnitIso T.topology
      (ConstantCompletion.quotient T.topology A I n)).hom_inv_id
  calc (T.quotientUnit A I n).val.app V (1 : (T.ring A).obj.obj V) =
      (ConstantCompletion.ScalarTensorComparison.scalarUnitIso T.topology
        (ConstantCompletion.quotient T.topology A I n)).inv.val.app V
        (((T.finiteModuleAdjunction A I n).unit.app _).val.app V
          (1 : (T.ring A).obj.obj V)) := rfl
    _ = _ := by
      erw [h1, ← h2]
      exact h3

/-- The identification `M ⊗ A/I^(n+1) ≅ res(change M)` sends `m ⊗ 1` to `1 ⊗ m`. -/
theorem Site.tensorQuotientIso_unit (M : T.modules A) :
    ((SheafOfModules.monoidalCategory (T.ring A)).rightUnitor M).inv ≫
      ((T.tensor A).obj M).map (T.quotientUnit A I n) ≫
      (T.tensorQuotientIso A I n).hom.app M =
    (T.finiteModuleAdjunction A I n).unit.app M := by
  let := SheafOfModules.monoidalCategory (T.ring A)
  let := SheafOfModules.symmetricCategory (T.ring A)
  ext V m
  have hρ := ConstantCompletion.ScalarTensorComparison.rightUnitor_inv_pure T.topology
    (T.ring A) M V m
  have hw : (((T.tensor A).obj M).map (T.quotientUnit A I n)).val.app V
      (SheafOfModules.RingedTensor.pure (T.ring A) M (SheafOfModules.unit _) V m
        (1 : (T.ring A).obj.obj V)) =
      SheafOfModules.RingedTensor.pure (T.ring A) M (T.quotientModule A I n) V m
        ((T.quotientUnit A I n).val.app V (1 : (T.ring A).obj.obj V)) := by
    have hw0 : ((T.tensor A).obj M).map (T.quotientUnit A I n) =
        MonoidalCategory.whiskerLeft M (T.quotientUnit A I n) := rfl
    rw [hw0, ← MonoidalCategory.id_tensorHom]
    erw [SheafOfModules.RingedTensor.pure_map]
    rfl
  have hβ (s : (ConstantCompletion.finite T.topology A I n).obj.obj V) :
      (β_ (T.quotientModule A I n) M).inv.val.app V
        (SheafOfModules.RingedTensor.pure (T.ring A) M (T.quotientModule A I n) V m s) =
      SheafOfModules.RingedTensor.pure (T.ring A) (T.quotientModule A I n) M V s m := by
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
    erw [TwistedActionRingedSite.TensorRestriction.pure_braiding]
    rfl
  calc ((((SheafOfModules.monoidalCategory (T.ring A)).rightUnitor M).inv ≫
      ((T.tensor A).obj M).map (T.quotientUnit A I n) ≫
      (T.tensorQuotientIso A I n).hom.app M).val.app V) m =
      (T.quotientTensorComponent A I n M).hom.val.app V
        ((β_ (T.quotientModule A I n) M).inv.val.app V
        ((((T.tensor A).obj M).map (T.quotientUnit A I n)).val.app V
          (((SheafOfModules.monoidalCategory (T.ring A)).rightUnitor M).inv.val.app V m))) := rfl
    _ = _ := by
      erw [hρ, hw, T.quotientUnit_one A I n V, hβ, T.quotientTensorComponent_pure A I n M V 1 m,
        T.finiteModuleAdjunction_unit_app_apply A I n M V m]


/-- The identification `A/I^(n+1) ≅ res(change A)` of the quotient module with the reduction
of the unit. -/
def Site.quotientModuleIso :
    T.quotientModule A I n ≅ (T.moduleReduction A I n).obj (SheafOfModules.unit _) :=
  ((SheafOfModules.monoidalCategory (T.ring A)).leftUnitor (T.quotientModule A I n)).symm ≪≫
    (T.tensorQuotientIso A I n).app (SheafOfModules.unit _)

/-- Under `A/I^(n+1) ≅ res(change A)`, the quotient map is the unit of finite scalar
extension. -/
theorem Site.quotientUnit_quotientModuleIso :
    T.quotientUnit A I n ≫ (T.quotientModuleIso A I n).hom =
      (T.finiteModuleAdjunction A I n).unit.app (SheafOfModules.unit _) := by
  let := SheafOfModules.monoidalCategory (T.ring A)
  rw [← T.tensorQuotientIso_unit A I n (SheafOfModules.unit _)]
  dsimp only [Site.quotientModuleIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom]
  rw [MonoidalCategory.leftUnitor_inv_naturality_assoc]
  erw [MonoidalCategory.unitors_inv_equal]
  rfl

/-- The unit `M ⟶ res(change M)` of finite scalar extension is an epimorphism. -/
theorem Site.finiteModuleAdjunction_unit_epi (M : T.modules A) :
    Epi ((T.finiteModuleAdjunction A I n).unit.app M) := by
  have h : (T.finiteModuleAdjunction A I n).unit.app M =
      (ConstantCompletion.scalarAdj (ConstantCompletion.quotient T.topology A I n)).unit.app M := by
    apply (ConstantCompletion.underlying (T.ring A)).map_injective
    rw [finiteModuleAdjunction_unit_underlying, ConstantCompletion.insertion_eq_unit]
  rw [h]
  exact quotientUnit_epi T A I n M

end CategoryTheory.AdicSites
