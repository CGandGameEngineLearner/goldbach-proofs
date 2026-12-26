/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.MateConjugateComp
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.ConjugateHomEquiv
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareCube
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoFactors

/-!
# The completed mate as the derived limit of the tower mate

Source: Stacks Project, Tags 099N, 0941 and 0E48.

## Main statements

- `completeExchange_comparison`: under `comparisonS` and `comparisonT`, the mate of the
  completed adjunctions is the derived limit of the strict tower mate.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.AdicSites
attribute [local irreducible] HasDerivedCategory.standard constantSheaf
  SheafOfModules.monoidalCategory SheafOfModules.symmetricCategory
  CochainComplex.IsAcyclicTensorKFlat CochainComplex.IsKFlatIndependentCoefficients

attribute [local irreducible] ConstantCompletion.quotientPresentation
  ConstantCompletion.strictLimit ConstantCompletion.derivedExtension ConstantCompletion.derivedPull
  ConstantCompletion.pull

variable {Y X Y' X' : Site.{u}}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The unit of the completed adjunction is the ordinary unit followed by the direct image
of the completion unit. -/
theorem Morphism.completeAdjunction_unit_app_hom {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) (M : V.Complete A I) :
    ((f.completeAdjunction A I).unit.app M).hom =
      (f.adj A).unit.app M.obj ≫ (f.push A).map ((U.unit A I).app ((f.pull A).obj M.obj)) := by
  have h := (f.completeAdjunction_existsUnique A I).exists.choose_spec M _ (𝟙 _)
  change ((f.completeAdjunction A I).homEquiv _ _ (𝟙 _)).hom = _ at h
  rw [Adjunction.homEquiv_id] at h
  rw [h, Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.id_hom]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The completion unit followed by the counit of the completed adjunction is the ordinary
counit. -/
theorem Morphism.unit_comp_completeAdjunction_counit_app_hom {V U : Site.{u}}
    (f : Morphism V U) (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (L : U.Complete A I) :
    (U.unit A I).app ((f.pull A).obj ((f.push A).obj L.obj)) ≫
        ((f.completeAdjunction A I).counit.app L).hom = (f.adj A).counit.app L.obj := by
  have h := (f.completeAdjunction_existsUnique A I).exists.choose_spec
    ((f.completePush A I).obj L) L ((f.completeAdjunction A I).counit.app L)
  change ((f.completeAdjunction A I).homEquiv _ _ _).hom = _ at h
  rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components,
    ObjectProperty.FullSubcategory.id_hom] at h
  have h' := congrArg ((f.adj A).homEquiv _ _).symm h
  erw [Equiv.symm_apply_apply] at h'
  exact h'.symm.trans ((f.adj A).homEquiv_symm_id _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Precomposed with the completion unit, the completed exchange is the ordinary exchange
followed by the direct image of the completion unit. -/
theorem unit_comp_completeExchange_app_hom
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (K : X.Complete A I) :
    (Y'.unit A I).app ((g.pull A).obj ((f.push A).obj K.obj)) ≫
        ((completeExchange sq A I).app K).hom =
      (ordinaryExchange sq A).app K.obj ≫
        (k.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj)) := by
  have hc : conjugateEquiv ((f.completeAdjunction A I).comp (h.completeAdjunction A I))
      ((g.completeAdjunction A I).comp (k.completeAdjunction A I)) (completeSquare sq A I).hom =
      (completeRightSquare sq A I).hom := by
    rw [← conjugateIsoEquiv_apply_hom]
    exact congrArg Iso.hom (Equiv.apply_symm_apply _ _)
  have ho : conjugateEquiv ((f.adj A).comp (h.adj A)) ((g.adj A).comp (k.adj A))
      (derivedSquare sq A).hom = (rightSquare sq A).hom := by
    rw [← conjugateIsoEquiv_apply_hom]
    rfl
  dsimp only [completeExchange, ordinaryExchange]
  rw [mateEquiv_app_eq_conjugateEquiv _ (g.completeAdjunction A I) (h.completeAdjunction A I),
    mateEquiv_app_eq_conjugateEquiv _ (g.adj A) (h.adj A), hc, ho]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  erw [← (Y'.unit A I).naturality_assoc, ← (Y'.unit A I).naturality_assoc,
    Morphism.unit_comp_completeAdjunction_counit_app_hom]
  change (g.pull A).map ((f.push A).map ((h.completeAdjunction A I).unit.app K).hom) ≫
      (g.pull A).map ((rightSquare sq A).hom.app
        ((X'.completion A I).obj ((h.pull A).obj K.obj))) ≫
      (g.adj A).counit.app ((k.push A).obj ((X'.completion A I).obj ((h.pull A).obj K.obj))) = _
  have hr : (f.push A).map ((h.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj))) ≫
      (rightSquare sq A).hom.app ((X'.completion A I).obj ((h.pull A).obj K.obj)) =
      (rightSquare sq A).hom.app ((h.pull A).obj K.obj) ≫
        (g.push A).map ((k.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj))) :=
    (rightSquare sq A).hom.naturality _
  have he : (g.pull A).map ((g.push A).map
      ((k.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj)))) ≫
      (g.adj A).counit.app ((k.push A).obj ((X'.completion A I).obj ((h.pull A).obj K.obj))) =
      (g.adj A).counit.app ((k.push A).obj ((h.pull A).obj K.obj)) ≫
        (k.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj)) :=
    (g.adj A).counit.naturality _
  calc _ = (g.pull A).map ((f.push A).map ((h.adj A).unit.app K.obj) ≫
          (f.push A).map ((h.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj))) ≫
          (rightSquare sq A).hom.app ((X'.completion A I).obj ((h.pull A).obj K.obj))) ≫
        (g.adj A).counit.app
          ((k.push A).obj ((X'.completion A I).obj ((h.pull A).obj K.obj))) := by
        rw [Morphism.completeAdjunction_unit_app_hom]
        simp only [Functor.map_comp, Category.assoc]
    _ = _ := by
        rw [hr]
        simp only [Functor.map_comp, Category.assoc]
        rw [he]

/-- The completion unit, with its target written as the derived limit of the reduction. -/
def Site.limitUnit (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A) :
    𝟭 (T.derived A) ⟶ T.reduction A I ⋙ T.rlim A :=
  T.unit A I

theorem Site.limitUnit_app (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A)
    (M : T.derived A) : (T.limitUnit A I).app M = (T.unit A I).app M :=
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The derived constant tower maps to the derived quotient tower: the adjunct of the
completion unit under the constant-tower/derived-limit adjunction.
Source: Stacks 0941, 099M. -/
def Site.deltaReduction (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A) :
    T.delta A ⟶ T.reduction A I where
  app M := ((T.deltaAdjunction A).homEquiv _ _).symm ((T.limitUnit A I).app M)
  naturality M N a := by
    rw [← Adjunction.homEquiv_naturality_left_symm,
      ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    exact (T.limitUnit A I).naturality a

/-- The completion unit factors through the derived constant tower. -/
theorem Site.unit_app_eq_deltaReduction (T : Site.{u}) (A : Type u) [CommRing A]
    (I : Ideal A) (M : T.derived A) :
    (T.limitUnit A I).app M =
      (T.deltaAdjunction A).unit.app M ≫ (T.rlim A).map ((T.deltaReduction A I).app M) := by
  exact ((Equiv.apply_symm_apply ((T.deltaAdjunction A).homEquiv _ _) _).symm.trans
    ((T.deltaAdjunction A).homEquiv_unit _ _ _))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary strict-limit unit is the constant-limit unit followed by the limit of the
quotient unit. -/
private theorem ordinaryUnit_eq_constLimAdj (T : Site.{u}) (A : Type u) [CommRing A]
    (I : Ideal A) (P : CochainComplex (T.modules A) ℤ) :
    ConstantCompletion.ordinaryUnit T.topology A I false P =
      (NatTrans.mapHomologicalComplex
          (constLimAdj : ConstantCompletion.constantTower T.topology (T.ring A) ⊣
            (lim : T.towers A ⥤ T.modules A)).unit (.up ℤ)).app P ≫
        (ConstantCompletion.ordinaryLimit (T.ring A)).map
          ((NatTrans.mapHomologicalComplex
            (ConstantCompletion.reductionUnit T.topology A I false) (.up ℤ)).app P) := by
  refine (ConstantCompletion.ordinaryUnit_existsUnique T.topology A I false P).unique
    (ConstantCompletion.ordinaryUnit_existsUnique T.topology A I false P).exists.choose_spec ?_
  intro q n
  change (limit.lift _ ⟨_, 𝟙 _⟩ ≫ lim.map
    ((ConstantCompletion.reductionUnit T.topology A I false).app (P.X q))) ≫
      limit.π _ (op n) = _
  rw [Category.assoc, lim_map, limMap_π, limit.lift_π_assoc]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On a flat-term K-flat complex, the derived constant-tower/reduction map is the quotient
unit of the strict reduction tower.
Source: Stacks 0941, 099M. -/
theorem Site.deltaReduction_app_Q (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A)
    (P : CochainComplex (T.modules A) ℤ)
    (hP : P.IsAcyclicTensorKFlat ∧ ∀ q : ℤ, (P.X q).IsFlat) :
    (T.deltaReduction A I).app (DerivedCategory.Q.obj P) ≫
        (ConstantCompletion.quotientPresentation T.topology A I false).comparison.app P =
      (ConstantCompletion.constantTower T.topology (T.ring A)).mapDerivedCategoryFactors.hom.app
          P ≫
        (ConstantCompletion.TQ (T.ring A)).map ((NatTrans.mapHomologicalComplex
          (ConstantCompletion.reductionUnit T.topology A I false) (.up ℤ)).app P) := by
  apply ((T.deltaAdjunction A).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  erw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  have hu := (ConstantCompletion.quotientPresentation T.topology A I false).laws.2.2 P
    ((Site.isAcyclicTensorKFlat_iff P).1 hP.1) hP.2
  have hd := (T.deltaAdjunction_existsUnique A).exists.choose_spec P
  have hl := (ConstantCompletion.limitComparison (T.ring A)).naturality
    ((NatTrans.mapHomologicalComplex
      (ConstantCompletion.reductionUnit T.topology A I false) (.up ℤ)).app P)
  change (T.deltaAdjunction A).unit.app _ ≫ (T.rlim A).map _ = _ at hd
  erw [hd, Category.assoc, ← hl, hu, ordinaryUnit_eq_constLimAdj, Functor.map_comp,
    Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On underlying sheaves, the quotient unit of the strict reduction tower is the insertion
`m ↦ 1 ⊗ m`. -/
private theorem underlying_reductionUnit (T : Site.{u}) (A : Type u) [CommRing A]
    (I : Ideal A) (M : T.modules A) (n : ℕ) :
    (ConstantCompletion.underlying (T.ring A)).map
        (((ConstantCompletion.reductionUnit T.topology A I false).app M).app (op n)) =
      ConstantCompletion.insertion (ConstantCompletion.quotient T.topology A I n) M := by
  apply (ConstantCompletion.insertion_existsUnique
    (ConstantCompletion.quotient T.topology A I n) M).unique
  · intro W m
    exact (ConstantCompletion.reductionUnit_existsUnique T.topology A I false
      ).exists.choose_spec M n W m
  · exact (ConstantCompletion.insertion_existsUnique
      (ConstantCompletion.quotient T.topology A I n) M).exists.choose_spec

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The strict reduction/inverse-image comparison carries the quotient unit to the quotient
unit. -/
private theorem moduleReductionPullIso_reductionUnit {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (M : V.modules A) (n : ℕ) :
    (f.modulePull A).map (((ConstantCompletion.reductionUnit V.topology A I false).app M).app
        (op n)) ≫ ((f.moduleReductionPullIso A I).hom.app M).app (op n) =
      ((ConstantCompletion.reductionUnit U.topology A I false).app
        ((f.modulePull A).obj M)).app (op n) := by
  apply (ConstantCompletion.underlying (U.ring A)).map_injective
  have := constantPullInsertion_isIso f A M
  apply (cancel_epi (ConstantCompletion.pullInsertion f.algebra
    (ConstantCompletion.constantMap f.algebra A) M)).mp
  rw [Functor.map_comp, ← Category.assoc, ← pullInsertion_naturality,
    underlying_reductionUnit, Category.assoc, underlying_reductionUnit]
  exact (f.moduleReductionPullIso_existsUnique A I).exists.choose_spec M n

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The source side of `Morphism.deltaReduction_pull_Q`, followed by the comparison of the
reduction of the inverse image, written with the quotient unit on `V`. -/
private theorem Morphism.deltaReduction_pull_Q_source {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (P : CochainComplex (V.modules A) ℤ)
    (hP : P.IsAcyclicTensorKFlat ∧ ∀ q : ℤ, (P.X q).IsFlat) :
    ((f.towerPull A).map ((V.deltaReduction A I).app (DerivedCategory.Q.obj P)) ≫
        (f.reductionPullIso A I).hom.app (DerivedCategory.Q.obj P)) ≫
        (U.reduction A I).map ((f.modulePull A).mapDerivedCategoryFactors.hom.app P) ≫
        (ConstantCompletion.quotientPresentation U.topology A I false).comparison.app
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj P) =
      (f.towerPull A).map ((ConstantCompletion.constantTower V.topology
          (V.ring A)).mapDerivedCategoryFactors.hom.app P) ≫
        (f.towerPull A).map ((ConstantCompletion.TQ (V.ring A)).map
          ((NatTrans.mapHomologicalComplex (ConstantCompletion.reductionUnit V.topology A I false)
            (.up ℤ)).app P)) ≫
        (f.towerModulePull A).mapDerivedCategoryFactors.hom.app
          (((ConstantCompletion.reductionTower V.topology A I false).mapHomologicalComplex
            (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((f.moduleReductionPullComplexIso A I).hom.app P) := by
  have hrP := (f.reductionPullIso_existsUnique A I).exists.choose_spec P hP.1 hP.2
  dsimp only [comparisonSquareFormula] at hrP
  change (f.reductionPullIso A I).hom.app _ ≫ _ ≫ _ = _ at hrP
  have hRV := V.deltaReduction_app_Q A I P hP
  rw [Category.assoc, hrP, ← (f.towerPull A).map_comp_assoc, hRV, Functor.map_comp,
    Category.assoc]

/-- The middle step of `Morphism.deltaReduction_pull_Q`: the reduction unit commutes with the
strict inverse-image comparison. -/
private theorem Morphism.deltaReduction_pull_Q_middle {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (P : CochainComplex (V.modules A) ℤ) :
    (f.towerPull A).map ((ConstantCompletion.constantTower V.topology
          (V.ring A)).mapDerivedCategoryFactors.hom.app P) ≫
        (f.towerPull A).map ((ConstantCompletion.TQ (V.ring A)).map
          ((NatTrans.mapHomologicalComplex (ConstantCompletion.reductionUnit V.topology A I false)
            (.up ℤ)).app P)) ≫
        (f.towerModulePull A).mapDerivedCategoryFactors.hom.app
          (((ConstantCompletion.reductionTower V.topology A I false).mapHomologicalComplex
            (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((f.moduleReductionPullComplexIso A I).hom.app P) =
      (Functor.mapDerivedCategorySquareIso (f.constantModulePullIso A)).hom.app
          (DerivedCategory.Q.obj P) ≫
        (ConstantCompletion.constantTower U.topology (U.ring A)).mapDerivedCategory.map
          ((f.modulePull A).mapDerivedCategoryFactors.hom.app P) ≫
        (ConstantCompletion.constantTower U.topology (U.ring A)).mapDerivedCategoryFactors.hom.app
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (ConstantCompletion.reductionUnit U.topology A I false)
            (.up ℤ)).app (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj P)) := by
  have hc := Functor.mapDerivedCategorySquareIso_hom_app_factors _ _ _ _
    (f.constantModulePullIso A) P
  have ht := (f.towerModulePull A).mapDerivedCategoryFactors.hom.naturality
    ((NatTrans.mapHomologicalComplex
      (ConstantCompletion.reductionUnit V.topology A I false) (.up ℤ)).app P)
  have hm : (NatTrans.mapHomologicalComplex (f.constantModulePullIso A).hom (.up ℤ)).app P ≫
      (NatTrans.mapHomologicalComplex
        (ConstantCompletion.reductionUnit U.topology A I false) (.up ℤ)).app
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj P) =
      ((f.towerModulePull A).mapHomologicalComplex (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex
          (ConstantCompletion.reductionUnit V.topology A I false) (.up ℤ)).app P) ≫
        (f.moduleReductionPullComplexIso A I).hom.app P := by
    ext q : 1
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      Morphism.moduleReductionPullComplexIso_hom_app_f]
    apply NatTrans.ext
    funext n
    exact (Category.id_comp _).trans
      (moduleReductionPullIso_reductionUnit f A I (P.X q) n.unop).symm
  erw [reassoc_of% ht]
  rw [← Functor.map_comp, ← hm, Functor.map_comp]
  erw [← reassoc_of% hc]

/-- The target side of `Morphism.deltaReduction_pull_Q`, followed by the comparison of the
reduction of the inverse image, through the derived square isomorphism. -/
private theorem Morphism.deltaReduction_pull_Q_target {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (P : CochainComplex (V.modules A) ℤ)
    (hP : P.IsAcyclicTensorKFlat ∧ ∀ q : ℤ, (P.X q).IsFlat) :
    ((f.constantPullIso A).hom.app (DerivedCategory.Q.obj P) ≫
        (U.deltaReduction A I).app ((f.pull A).obj (DerivedCategory.Q.obj P))) ≫
        (U.reduction A I).map ((f.modulePull A).mapDerivedCategoryFactors.hom.app P) ≫
        (ConstantCompletion.quotientPresentation U.topology A I false).comparison.app
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj P) =
      (Functor.mapDerivedCategorySquareIso (f.constantModulePullIso A)).hom.app
          (DerivedCategory.Q.obj P) ≫
        (ConstantCompletion.constantTower U.topology (U.ring A)).mapDerivedCategory.map
          ((f.modulePull A).mapDerivedCategoryFactors.hom.app P) ≫
        (ConstantCompletion.constantTower U.topology (U.ring A)).mapDerivedCategoryFactors.hom.app
          (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (ConstantCompletion.reductionUnit U.topology A I false)
            (.up ℤ)).app (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj P)) := by
  have hfP := ConstantCompletion.pull_flat_kFlat f.algebra f.direct f.adjunction
    (ConstantCompletion.constantMap f.algebra A) P hP.1 hP.2
  have hRU := U.deltaReduction_app_Q A I _ ⟨hfP.1, hfP.2⟩
  have hn := (U.deltaReduction A I).naturality
    ((f.modulePull A).mapDerivedCategoryFactors.hom.app P)
  rw [Category.assoc]
  erw [← reassoc_of% hn, hRU]
  rfl

/-- `Morphism.deltaReduction_pull` on a flat-term K-flat complex. -/
private theorem Morphism.deltaReduction_pull_Q {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (P : CochainComplex (V.modules A) ℤ)
    (hP : P.IsAcyclicTensorKFlat ∧ ∀ q : ℤ, (P.X q).IsFlat) :
    (f.towerPull A).map ((V.deltaReduction A I).app (DerivedCategory.Q.obj P)) ≫
        (f.reductionPullIso A I).hom.app (DerivedCategory.Q.obj P) =
      (f.constantPullIso A).hom.app (DerivedCategory.Q.obj P) ≫
        (U.deltaReduction A I).app ((f.pull A).obj (DerivedCategory.Q.obj P)) := by
  have hfP := ConstantCompletion.pull_flat_kFlat f.algebra f.direct f.adjunction
    (ConstantCompletion.constantMap f.algebra A) P hP.1 hP.2
  have hβ := (ConstantCompletion.quotientPresentation U.topology A I false).laws.2.1 _
    ((Site.isAcyclicTensorKFlat_iff _).1 hfP.1) hfP.2
  rw [← cancel_mono ((U.reduction A I).map
      ((f.modulePull A).mapDerivedCategoryFactors.hom.app P) ≫
    (ConstantCompletion.quotientPresentation U.topology A I false).comparison.app _)]
  exact ((f.deltaReduction_pull_Q_source A I P hP).trans
    (f.deltaReduction_pull_Q_middle A I P)).trans (f.deltaReduction_pull_Q_target A I P hP).symm

/-- The derived constant-tower/reduction map commutes with inverse image.
Source: Stacks 0941, 07A4. -/
theorem Morphism.deltaReduction_pull {V U : Site.{u}} (f : Morphism V U) (A : Type u)
    [CommRing A] (I : Ideal A) (N : V.derived A) :
    (f.towerPull A).map ((V.deltaReduction A I).app N) ≫ (f.reductionPullIso A I).hom.app N =
      (f.constantPullIso A).hom.app N ≫ (U.deltaReduction A I).app ((f.pull A).obj N) := by
  obtain ⟨P, s, hP, hs⟩ := V.flat_kFlat_resolution A (DerivedCategory.Q.objPreimage N)
  let e : DerivedCategory.Q.obj P ≅ N :=
    asIso (DerivedCategory.Q.map s) ≪≫ DerivedCategory.Q.objObjPreimageIso N
  let α : V.delta A ⋙ f.towerPull A ⟶ f.pull A ⋙ U.reduction A I :=
    Functor.whiskerRight (V.deltaReduction A I) (f.towerPull A) ≫ (f.reductionPullIso A I).hom
  let β : V.delta A ⋙ f.towerPull A ⟶ f.pull A ⋙ U.reduction A I :=
    (f.constantPullIso A).hom ≫ Functor.whiskerLeft (f.pull A) (U.deltaReduction A I)
  have hQ : α.app (DerivedCategory.Q.obj P) = β.app (DerivedCategory.Q.obj P) :=
    f.deltaReduction_pull_Q A I P hP
  change α.app N = β.app N
  rw [← cancel_epi ((V.delta A ⋙ f.towerPull A).map e.hom), α.naturality, β.naturality, hQ]

/-- The constant-tower comparisons are compatible with the tower and derived squares. -/
theorem constantPullIso_cube
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (N : Y.derived A) :
    (k.towerPull A).map ((g.constantPullIso A).hom.app N) ≫
        (k.constantPullIso A).hom.app ((g.pull A).obj N) ≫
        (X'.delta A).map ((derivedSquare sq A).hom.app N) =
      (towerSquare sq A).hom.app ((Y.delta A).obj N) ≫
        (h.towerPull A).map ((f.constantPullIso A).hom.app N) ≫
        (h.constantPullIso A).hom.app ((f.pull A).obj N) := by
  have hm : Functor.isoWhiskerLeft (ConstantCompletion.constantTower Y.topology (Y.ring A))
        (towerModuleSquare sq A) ≪≫
      Functor.isoWhiskerRight (f.constantModulePullIso A) (h.towerModulePull A) ≪≫
      Functor.isoWhiskerLeft (f.modulePull A) (h.constantModulePullIso A) =
    Functor.isoWhiskerRight (g.constantModulePullIso A) (k.towerModulePull A) ≪≫
      Functor.isoWhiskerLeft (g.modulePull A) (k.constantModulePullIso A) ≪≫
      Functor.isoWhiskerRight (moduleSquare sq A)
        (ConstantCompletion.constantTower X'.topology (X'.ring A)) := by
    refine Iso.ext (NatTrans.ext (funext fun M ↦ NatTrans.ext (funext fun n ↦ ?_)))
    simp [Morphism.constantModulePullIso, towerModuleSquare]
  exact (Functor.mapDerivedCategorySquareIso_cube (towerModuleSquare sq A)
    (f.constantModulePullIso A) (k.constantModulePullIso A) (moduleSquare sq A)
    (g.constantModulePullIso A) (h.constantModulePullIso A) hm N).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The two adjuncts in `unit_comp_rlim_towerExchange` agree. -/
private theorem towerExchange_adjunct
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (I : Ideal A) (K : X.derived A) :
    (k.towerPull A).map ((Y'.deltaReduction A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
        projectionComparison (f := f) (g := g) A I K) ≫
      (towerSquare sq A).hom.app ((f.towerPush A).obj ((X.reduction A I).obj K)) ≫
      (h.towerPull A).map ((f.towerAdjunction A).counit.app ((X.reduction A I).obj K)) =
    (k.constantPullIso A).hom.app ((g.pull A).obj ((f.push A).obj K)) ≫
      (X'.delta A).map ((derivedSquare sq A).hom.app ((f.push A).obj K) ≫
        (h.pull A).map ((f.adj A).counit.app K)) ≫
      (X'.deltaReduction A I).app ((h.pull A).obj K) ≫ (h.reductionPullIso A I).inv.app K := by
  have bg := g.deltaReduction_pull A I ((f.push A).obj K)
  have bf := f.deltaReduction_pull A I ((f.push A).obj K)
  have bh := h.deltaReduction_pull A I K
  have cube := constantPullIso_cube sq A ((f.push A).obj K)
  have ha : (Y'.deltaReduction A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
      projectionComparison (f := f) (g := g) A I K =
      (g.constantPullIso A).inv.app ((f.push A).obj K) ≫ (g.towerPull A).map
        ((Y.deltaReduction A I).app ((f.push A).obj K) ≫ f.towerProjection A I K) := by
    dsimp only [projectionComparison]
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_epi ((g.constantPullIso A).hom.app _), Iso.hom_inv_id_app_assoc,
      ← Category.assoc, ← bg, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hb : (Y.deltaReduction A I).app ((f.push A).obj K) ≫ f.towerProjection A I K =
      (f.towerAdjunction A).homEquiv _ _ ((f.constantPullIso A).hom.app ((f.push A).obj K) ≫
        (X.delta A).map ((f.adj A).counit.app K) ≫ (X.deltaReduction A I).app K) := by
    dsimp only [Morphism.towerProjection]
    rw [← Adjunction.homEquiv_naturality_left, ← Category.assoc, bf, Category.assoc]
    congr 2
    exact ((X.deltaReduction A I).naturality ((f.adj A).counit.app K)).symm
  have hbh : (X'.deltaReduction A I).app ((h.pull A).obj K) ≫ (h.reductionPullIso A I).inv.app K =
      (h.constantPullIso A).inv.app K ≫ (h.towerPull A).map ((X.deltaReduction A I).app K) := by
    rw [← cancel_epi ((h.constantPullIso A).hom.app _), Iso.hom_inv_id_app_assoc,
      ← Category.assoc, ← bh, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hcube : (k.constantPullIso A).hom.app ((g.pull A).obj ((f.push A).obj K)) ≫
      (X'.delta A).map ((derivedSquare sq A).hom.app ((f.push A).obj K)) ≫
      (h.constantPullIso A).inv.app ((f.pull A).obj ((f.push A).obj K)) =
      (k.towerPull A).map ((g.constantPullIso A).inv.app ((f.push A).obj K)) ≫
        (towerSquare sq A).hom.app ((Y.delta A).obj ((f.push A).obj K)) ≫
        (h.towerPull A).map ((f.constantPullIso A).hom.app ((f.push A).obj K)) := by
    rw [← cancel_epi ((k.towerPull A).map ((g.constantPullIso A).hom.app _)),
      ← (k.towerPull A).map_comp_assoc, Iso.hom_inv_id_app, (k.towerPull A).map_id,
      Category.id_comp, ← cancel_mono ((h.constantPullIso A).hom.app _)]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact cube
  have hw := ((f.towerAdjunction A).homEquiv_counit _ _
    ((f.towerAdjunction A).homEquiv _ _ ((f.constantPullIso A).hom.app ((f.push A).obj K) ≫
      (X.delta A).map ((f.adj A).counit.app K) ≫ (X.deltaReduction A I).app K))).symm
  rw [Equiv.symm_apply_apply] at hw
  have hs := (towerSquare sq A).hom.naturality ((f.towerAdjunction A).homEquiv _ _
    ((f.constantPullIso A).hom.app ((f.push A).obj K) ≫
      (X.delta A).map ((f.adj A).counit.app K) ≫ (X.deltaReduction A I).app K))
  have hn := (h.constantPullIso A).inv.naturality ((f.adj A).counit.app K)
  dsimp only [Functor.comp_map] at hs hn
  rw [ha, hb, Functor.map_comp, Category.assoc]
  erw [reassoc_of% hs]
  rw [← (h.towerPull A).map_comp, hw, hbh, (X'.delta A).map_comp, Category.assoc]
  erw [reassoc_of% hn, reassoc_of% hcube]
  simp only [Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Precomposed with the completion unit, the derived limit of the tower exchange is the
ordinary exchange followed by the completion unit and the direct-image/limit comparison.
Source: Stacks 0941, 0E48, 0A07. -/
theorem unit_comp_rlim_towerExchange
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (I : Ideal A) (K : X.derived A) :
    (Y'.limitUnit A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
        (Y'.rlim A).map (projectionComparison (f := f) (g := g) A I K) ≫
        (Y'.rlim A).map ((towerExchange sq A).app ((X.reduction A I).obj K)) =
      (ordinaryExchange sq A).app K ≫
        (k.push A).map ((X'.limitUnit A I).app ((h.pull A).obj K)) ≫
        (k.directLimitIso A).hom.app ((X'.reduction A I).obj ((h.pull A).obj K)) ≫
        (Y'.rlim A).map ((k.towerPush A).map ((h.reductionPullIso A I).inv.app K)) := by
  let adj₁ := (k.adj A).comp (X'.deltaAdjunction A)
  let adj₂ := (Y'.deltaAdjunction A).comp (k.towerAdjunction A)
  have hdl : (k.directLimitIso A).hom = conjugateEquiv adj₁ adj₂ (k.constantPullIso A).hom :=
    rfl
  apply (adj₂.homEquiv _ _).symm.injective
  have hL : (adj₂.homEquiv _ _).symm
      ((Y'.limitUnit A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
        (Y'.rlim A).map (projectionComparison (f := f) (g := g) A I K) ≫
        (Y'.rlim A).map ((towerExchange sq A).app ((X.reduction A I).obj K))) =
      (k.towerPull A).map ((Y'.deltaReduction A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
          projectionComparison (f := f) (g := g) A I K) ≫
        (towerSquare sq A).hom.app ((f.towerPush A).obj ((X.reduction A I).obj K)) ≫
        (h.towerPull A).map ((f.towerAdjunction A).counit.app ((X.reduction A I).obj K)) := by
    simp only [adj₂, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    rw [← Functor.map_comp]
    erw [Adjunction.homEquiv_naturality_right_symm]
    change ((k.towerAdjunction A).homEquiv _ _).symm
      ((Y'.deltaReduction A I).app _ ≫ _ ≫ _) = _
    rw [← Category.assoc, Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_counit]
    congr 1
    exact mateEquiv_counit (f.towerAdjunction A) (k.towerAdjunction A)
      (TwoSquare.mk _ _ _ _ (towerSquare sq A).hom) ((X.reduction A I).obj K)
  have hR : (adj₂.homEquiv _ _).symm ((ordinaryExchange sq A).app K ≫
        (k.push A).map ((X'.limitUnit A I).app ((h.pull A).obj K)) ≫
        (k.directLimitIso A).hom.app ((X'.reduction A I).obj ((h.pull A).obj K)) ≫
        (Y'.rlim A).map ((k.towerPush A).map ((h.reductionPullIso A I).inv.app K))) =
      (k.constantPullIso A).hom.app ((g.pull A).obj ((f.push A).obj K)) ≫
        (X'.delta A).map ((derivedSquare sq A).hom.app ((f.push A).obj K) ≫
          (h.pull A).map ((f.adj A).counit.app K)) ≫
        (X'.deltaReduction A I).app ((h.pull A).obj K) ≫ (h.reductionPullIso A I).inv.app K := by
    have h1 := Adjunction.homEquiv_naturality_right_symm adj₂
      ((ordinaryExchange sq A).app K ≫
        (k.push A).map ((X'.limitUnit A I).app ((h.pull A).obj K)) ≫
        (k.directLimitIso A).hom.app ((X'.reduction A I).obj ((h.pull A).obj K)))
      ((h.reductionPullIso A I).inv.app K)
    simp only [Category.assoc] at h1
    erw [h1]
    have h2 := Adjunction.homEquiv_comp_conjugateEquiv_app adj₁ adj₂ (k.constantPullIso A).hom
      ((adj₁.homEquiv _ _).symm ((ordinaryExchange sq A).app K ≫
        (k.push A).map ((X'.limitUnit A I).app ((h.pull A).obj K))))
    rw [Equiv.apply_symm_apply] at h2
    rw [hdl, ← Category.assoc ((ordinaryExchange sq A).app K)]
    erw [h2, Equiv.symm_apply_apply]
    rw [Category.assoc]
    congr 1
    have h3 := mateEquiv_counit (f.adj A) (k.adj A)
      (TwoSquare.mk _ _ _ _ (derivedSquare sq A).hom) K
    simp only [adj₁, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    erw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_counit]
    change ((X'.deltaAdjunction A).homEquiv _ _).symm
      (((k.pull A).map ((ordinaryExchange sq A).app K) ≫ (k.adj A).counit.app _) ≫ _) ≫ _ = _
    dsimp only [ordinaryExchange] at h3 ⊢
    rw [h3, Adjunction.homEquiv_naturality_left_symm, Category.assoc]
    rfl
  rw [hL]
  erw [hR]
  exact towerExchange_adjunct sq A I K

/-- The completed exchange agrees with the derived limit of the tower exchange, under
the comparisons `comparisonS` and `comparisonT`.
Source: Stacks 099N, 0941, 0E48. -/
theorem completeExchange_comparison
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    Functor.whiskerRight (completeExchange sq A I) (ObjectProperty.ι (Y'.IsComplete A I)) ≫
        (comparisonT (h := h) (k := k) A I).hom =
      comparisonS (f := f) (g := g) A I ≫
        Functor.whiskerRight
          (Functor.whiskerLeft (ObjectProperty.ι (X.IsComplete A I) ⋙ X.reduction A I)
            (towerExchange sq A)) (Y'.rlim A) := by
  ext K
  let e := comparisonTComponent (h := h) (k := k) A I K
  have h2 := unit_comp_rlim_towerExchange sq A I K.obj
  have key : ((completeExchange sq A I).app K).hom =
      ((Y'.rlim A).map (projectionComparison (f := f) (g := g) A I K.obj) ≫
        (Y'.rlim A).map ((towerExchange sq A).app ((X.reduction A I).obj K.obj))) ≫ e.inv := by
    apply ((Y'.completion_properties A I).2.1 ((g.pull A).obj ((f.push A).obj K.obj)) _
      ((k.completePush A I).obj ((h.completePull A I).obj K)).property).1
    dsimp only
    rw [unit_comp_completeExchange_app_hom]
    refine ((Iso.eq_comp_inv e).2 ?_).trans (Category.assoc _ _ _)
    exact (Category.assoc _ _ _).trans h2.symm
  change ((completeExchange sq A I).app K).hom ≫ e.hom = _
  rw [key]
  exact (Category.assoc _ _ _).trans ((congrArg (fun t ↦ _ ≫ t) (Iso.inv_hom_id e)).trans
    (Category.comp_id _))

end CategoryTheory.AdicSites
