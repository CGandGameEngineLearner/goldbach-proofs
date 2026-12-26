/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientMate
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientReductionPull
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison

/-!
# The finite projection map as a projection map in the coefficient variable

Source: Stacks Project, Tags 0B56 and 0944.

The projection map `(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` with coefficients `A` is the
mate, under `f^* ⊣ Rf_*`, of the canonical comparison between inverse image and derived
reduction. Let `J` be a K-injective complex and `N` a K-flat complex on `V` with a
quasi-isomorphism `N → A/I^(n+1)`. Derived reduction is computed by tensoring with `N` on
every complex, compatibly with inverse image, so the projection map at `J` is identified with
the projection map `Morphism.coefficientMate` of `N`.

## Main definitions

- `Morphism.finiteTensorProjection`: the projection map with the original coefficients `A`.

## Main statements

- `Morphism.finiteTensorProjection_isIso_of_coefficientMate`: if the coefficient-variable
  projection map is invertible at `N`, the projection map with coefficients `A` is invertible
  at `J`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory CategoryTheory.Limits TwoSquare

namespace CategoryTheory.AdicSites

/-- The projection map `(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` with coefficients `A`:
the mate, under the derived adjunction `f^* ⊣ Rf_*`, of the canonical isomorphism
`f^*(M ⊗ A/I^(n+1)) ≅ (f^* M) ⊗ A/I^(n+1)`. -/
def Morphism.finiteTensorProjection {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    TwoSquare (f.push A) (U.finiteReduction A I n ⋙ U.finiteRestriction A I n)
      (V.finiteReduction A I n ⋙ V.finiteRestriction A I n) (f.push A) :=
  mateEquiv (f.adj A) (f.adj A) (f.finiteTensorPullComparison A I n)

/-- The mate of a transformation `τ` that factors as `γ⁻¹ ≫ σ ≫ γ'` through isomorphisms
`γ, γ'` is the mate of `σ` conjugated by `γ, γ'`. -/
theorem mateEquiv_app_eq_of_whiskerRight_comp {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {R C' : C ⥤ C} {R' C'' : D ⥤ D}
    (γ : C' ≅ R) (γ' : C'' ≅ R') (σ : C' ⋙ F ⟶ F ⋙ C'') (τ : R ⋙ F ⟶ F ⋙ R')
    (h : Functor.whiskerRight γ.hom F ≫ τ = σ ≫ Functor.whiskerLeft F γ'.hom) (K : D) :
    (mateEquiv adj adj τ).app K =
      γ.inv.app (G.obj K) ≫ (mateEquiv adj adj σ).app K ≫ G.map (γ'.hom.app K) := by
  obtain rfl : τ = Functor.whiskerRight γ.inv F ≫ σ ≫ Functor.whiskerLeft F γ'.hom := by
    rw [← h, ← Category.assoc, ← Functor.whiskerRight_comp, γ.inv_hom_id,
      Functor.whiskerRight_id', Category.id_comp]
  simp only [mateEquiv_apply, Functor.comp_obj, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.map_comp, Category.assoc, Functor.rightUnitor_inv_app,
    Functor.leftUnitor_hom_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Functor.comp_map]
  rw [← adj.unit_naturality_assoc, ← G.map_comp_assoc (γ'.hom.app _), ← γ'.hom.naturality]
  simp

/-- The mate of `σ : C' ⋙ F ⟶ F ⋙ C''` under `F ⊣ G` at `K` is the adjunct of
`F(C'(G K)) ⟶ C''(F(G K)) ⟶ C'' K`. -/
theorem mateEquiv_app_eq_homEquiv_counit {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {C' : C ⥤ C} {C'' : D ⥤ D}
    (σ : C' ⋙ F ⟶ F ⋙ C'') (K : D) :
    (mateEquiv adj adj σ).app K =
      adj.homEquiv _ _ (σ.app (G.obj K) ≫ C''.map (adj.counit.app K)) := by
  simp [mateEquiv_apply, Adjunction.homEquiv_unit]

set_option backward.isDefEq.respectTransparency true in
/-- The two total-complex comparisons `f^*(X ⊗ N) ≅ f^*X ⊗ f^*N`, natural in `N` and in `X`
respectively, agree. -/
theorem Morphism.complexTensorPullIso_hom_app_eq {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (X N : CochainComplex (V.modules A) ℤ) :
    (f.complexTensorPullIso A X).hom.app N = (f.complexTensorPullIsoLeft A N).hom.app X := by
  ext k : 1
  apply ((f.moduleAdjunction A).homEquiv _ _).injective
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
  erw [← Adjunction.homEquiv_naturality_left]

set_option backward.isDefEq.respectTransparency true in
/-- On a complex `N`, the adjunct of the coefficient-variable projection map is the explicit
composite of `f^*` on derived categories, the total-complex comparison and the counit. -/
theorem Morphism.coefficientMateAdjunct_app_quotient {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (J : CochainComplex (U.modules A) ℤ)
    (N : CochainComplex (V.modules A) ℤ) :
    (f.coefficientMateAdjunct A J).app ((HomotopyCategory.quotient _ _).obj N) =
      (f.pull A).map ((DerivedCategory.quotientCompQhIso _).hom.app
          (((V.tensor A).map₂CochainComplex.flip.obj N).obj
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J))) ≫
      (f.modulePull A).mapDerivedCategoryFactors.hom.app
          (((V.tensor A).map₂CochainComplex.flip.obj N).obj
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map ((f.complexTensorPullIsoLeft A N).hom.app
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map (((U.tensor A).map₂CochainComplex.flip.obj
            (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)).map
          (f.complexCounit A J)) ≫
        (DerivedCategory.quotientCompQhIso _).inv.app
          (((U.tensor A).map₂CochainComplex.flip.obj
            (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)).obj J) := by
  have h₁ : (f.modulePull A).mapDerivedCategoryFactorsh.hom.app
      (((V.homotopyTensor A).obj ((HomotopyCategory.quotient _ _).obj
        (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J))).obj
          ((HomotopyCategory.quotient _ _).obj N)) =
      (f.pull A).map ((DerivedCategory.quotientCompQhIso _).hom.app
          (((V.tensor A).map₂CochainComplex.flip.obj N).obj
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J))) ≫
      (f.modulePull A).mapDerivedCategoryFactors.hom.app
          (((V.tensor A).map₂CochainComplex.flip.obj N).obj
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ≫
      (DerivedCategory.quotientCompQhIso _).inv.app (((f.modulePull A).mapHomologicalComplex
        (.up ℤ)).obj (((V.tensor A).map₂CochainComplex.flip.obj N).obj
          (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J))) := by
    refine ((f.modulePull A).mapDerivedCategoryFactorsh_hom_app
      (((V.tensor A).map₂CochainComplex.flip.obj N).obj
        (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J))).trans ?_
    have h : ((f.modulePull A).mapHomotopyCategoryFactors (.up ℤ)).inv.app
        (((V.tensor A).map₂CochainComplex.flip.obj N).obj
          (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) = 𝟙 _ := rfl
    rw [h]
    erw [DerivedCategory.Qh.map_id, Category.comp_id]
  simp only [coefficientMateAdjunct, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, homotopyTensorPullIso_hom_app, complexTensorPullIso_hom_app_eq]
  rw [reassoc_of% h₁, DerivedCategory.quotientCompQhIso_inv_naturality,
    DerivedCategory.quotientCompQhIso_inv_naturality_assoc]
  erw [Category.assoc, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a K-injective complex `J`, the counit of `f^* ⊣ Rf_*` is the localized termwise counit,
once `Rf_*` is computed termwise. -/
theorem Morphism.pull_map_pushObjQIso_inv_counit {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (J : CochainComplex (U.modules A) ℤ) [J.IsKInjective] :
    (f.pull A).map ((f.modulePush A).rightDerivedFunctorObjQIso J).inv ≫
        (f.adj A).counit.app (DerivedCategory.Q.obj J) =
      (f.modulePull A).mapDerivedCategoryFactors.hom.app
          (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map (f.complexCounit A J) := by
  have hc : f.complexCounit A J =
      ((f.moduleAdjunction A).mapHomologicalComplex (.up ℤ)).counit.app J := by
    ext i : 1
    exact (Adjunction.mapHomologicalComplex_counit_app_f (.up ℤ) _ J i).symm
  have hinv : ((f.modulePush A).rightDerivedFunctorObjQIso J).inv =
      (f.modulePush A).rightDerivedFunctorUnit.app ((HomotopyCategory.quotient _ _).obj J) := by
    simp only [Functor.rightDerivedFunctorObjQIso, Iso.trans_inv, Iso.symm_inv,
      Functor.mapIso_inv, Iso.app_inv, asIso_hom, Iso.app_hom]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have hf : (f.modulePull A).mapDerivedCategoryFactorsh.hom.app
      ((HomotopyCategory.quotient _ _).obj
        (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) =
      (f.modulePull A).mapDerivedCategoryFactors.hom.app
        (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J) := by
    rw [Functor.mapDerivedCategoryFactorsh_hom_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
      DerivedCategory.Qh.map_id, Category.comp_id]
  have h := ((f.moduleAdjunction A).mapHomotopyCategory (.up ℤ)).derivedε_fac_app
    (HomotopyCategory.quasiIso _ (.up ℤ)) (f.modulePull A).mapDerivedCategoryFactorsh.hom
    (f.modulePush A).rightDerivedFunctorUnit ((HomotopyCategory.quotient _ _).obj J)
  erw [hf] at h
  rw [Adjunction.mapHomotopyCategory_counit_app_quotient] at h
  rw [hinv, hc]
  exact h

/-- On a K-injective complex `J`, the commutation of inverse image with tensoring with `N`,
followed by the derived counit, is computed by the total-complex comparison and the termwise
counit. -/
theorem Morphism.coefficientReductionPullIso_hom_app_counit {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (J : CochainComplex (U.modules A) ℤ) [J.IsKInjective]
    (N : CochainComplex (V.modules A) ℤ) (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)) :
    (f.coefficientReductionPullIso A N hN hN').hom.app
        ((f.push A).obj (DerivedCategory.Q.obj J)) ≫
      (U.coefficientReduction A _ hN').map ((f.adj A).counit.app (DerivedCategory.Q.obj J)) =
    (f.pull A).map ((V.coefficientReduction A N hN).map
          ((f.modulePush A).rightDerivedFunctorObjQIso J).hom ≫
        (V.coefficientReductionFactors A N hN).hom.app
          (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ≫
      (f.modulePull A).mapDerivedCategoryFactors.hom.app
          (((V.tensor A).map₂CochainComplex.flip.obj N).obj
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map ((f.complexTensorPullIsoLeft A N).hom.app
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map (((U.tensor A).map₂CochainComplex.flip.obj
            (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)).map
          (f.complexCounit A J)) ≫
        (U.coefficientReductionFactors A _ hN').inv.app J := by
  have hε : (f.adj A).counit.app (DerivedCategory.Q.obj J) =
      (f.pull A).map ((f.modulePush A).rightDerivedFunctorObjQIso J).hom ≫
        (f.modulePull A).mapDerivedCategoryFactors.hom.app
          (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map (f.complexCounit A J) := by
    rw [← f.pull_map_pushObjQIso_inv_counit, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      Functor.map_id, Category.id_comp]
  have hσ := (f.coefficientReductionPullIso A N hN hN').hom.naturality
    ((f.modulePush A).rightDerivedFunctorObjQIso J).hom
  simp only [Functor.comp_map] at hσ
  rw [hε, Functor.map_comp, reassoc_of% hσ.symm, f.coefficientReductionPullIso_hom_app]
  have hfac := (U.coefficientReductionFactors A _ hN').inv.naturality (f.complexCounit A J)
  simp only [Functor.comp_map] at hfac
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (U.coefficientReduction A _ hN')
    ((f.modulePull A).mapDerivedCategoryFactors.inv.app _), Iso.inv_hom_id_app, Functor.map_id,
    Category.id_comp, ← hfac]

theorem Morphism.pull_map_quotientCompQhIso_inv_coefficientMateAdjunct {V U : Site.{u}}
    (f : Morphism V U) (A : Type u) [CommRing A] (J : CochainComplex (U.modules A) ℤ)
    (N : CochainComplex (V.modules A) ℤ) :
    (f.pull A).map ((DerivedCategory.quotientCompQhIso _).inv.app
          (((V.tensor A).map₂CochainComplex.flip.obj N).obj
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J))) ≫
        (f.coefficientMateAdjunct A J).app ((HomotopyCategory.quotient _ _).obj N) ≫
        (DerivedCategory.quotientCompQhIso _).hom.app
          (((U.tensor A).map₂CochainComplex.flip.obj
            (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)).obj J) =
      (f.modulePull A).mapDerivedCategoryFactors.hom.app
          (((V.tensor A).map₂CochainComplex.flip.obj N).obj
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map ((f.complexTensorPullIsoLeft A N).hom.app
            (((f.modulePush A).mapHomologicalComplex (.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map (((U.tensor A).map₂CochainComplex.flip.obj
            (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N)).map
          (f.complexCounit A J)) := by
  rw [f.coefficientMateAdjunct_app_quotient]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency true in
/-- If the coefficient-variable projection map of a K-flat resolution `N` of `A/I^(n+1)` is
invertible, the projection map with coefficients `A` is invertible at a K-injective `J`. -/
theorem Morphism.finiteTensorProjection_isIso_of_coefficientMate {V U : Site.{u}}
    (f : Morphism V U) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)
    (J : CochainComplex (U.modules A) ℤ) [J.IsKInjective]
    (N : CochainComplex (V.modules A) ℤ) (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N))
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (V.quotientModule A I n))
    [QuasiIso a]
    (h : IsIso ((f.coefficientMate A J).app ((HomotopyCategory.quotient _ _).obj N))) :
    IsIso ((f.finiteTensorProjection A I n).app (DerivedCategory.Q.obj J)) := by
  have : IsIso ((f.adj A).homEquiv _ _
      ((f.coefficientMateAdjunct A J).app ((HomotopyCategory.quotient _ _).obj N))) := by
    rwa [← coefficientMate_app]
  rw [finiteTensorProjection, mateEquiv_app_eq_of_whiskerRight_comp (f.adj A)
      (V.coefficientReductionIso A I n N hN a)
      (U.coefficientReductionIso A I n _ hN' (f.pullAugmentation A I n N a))
      (f.coefficientReductionPullIso A N hN hN').hom _
      (f.coefficientReductionIso_pull A I n N hN hN' a),
    mateEquiv_app_eq_homEquiv_counit, f.coefficientReductionPullIso_hom_app_counit A J N hN hN',
    ← reassoc_of% f.pull_map_quotientCompQhIso_inv_coefficientMateAdjunct,
    ← Functor.map_comp_assoc, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  erw [Adjunction.homEquiv_naturality_right]
  repeat' first
    | exact this
    | infer_instance
    | refine IsIso.comp_isIso' ?_ ?_
  exact (f.push A).map_isIso ((DerivedCategory.quotientCompQhIso _).app _).hom

end CategoryTheory.AdicSites
