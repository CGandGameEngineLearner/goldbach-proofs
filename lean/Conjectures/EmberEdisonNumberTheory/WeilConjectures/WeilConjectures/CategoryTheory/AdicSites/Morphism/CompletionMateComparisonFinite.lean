/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.StrictTower.ConstantNormalization.ConstantTowerDirectImageNormalization
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ConstantCompletionCore
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Constant.ConstantCompletionInverseImageSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoFactors

/-!
# Finite-level compatibilities of the strict quotient towers

Source: Stacks Project, Tags 0941, 06YY, 07A4, 099N, 0B56 and 0E48.

## Main statements

- `Morphism.evaluatePushIso_hom_eq_mate`: evaluation commutes with derived direct image by
  the mate of the evaluation/inverse-image comparison.
- `Morphism.finiteRestrictionPullIso_hom_eq_mate`: finite restriction commutes with inverse
  image by the mate of the finite reduction/inverse-image comparison.

## Implementation details

All comparisons are fixed by normalizations on flat-term K-flat representatives, so each
compatibility is checked on such representatives, where it reduces to an identity of module
sheaves that is tested on scalar insertions.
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

attribute [local irreducible] Morphism.moduleReductionPullComplexIso
  ConstantCompletion.reductionTower

variable {Y X Y' X' : Site.{u}}

/-- Evaluation of strict towers preserves K-injective complexes. -/
instance Site.evaluateModule_preservesKInjectiveComplexes (T : Site.{u}) (A : Type u)
    [CommRing A] (n : ℕ) : (T.evaluateModule A n).PreservesKInjectiveComplexes :=
  ⟨fun J _ ↦ tower_evaluation_isKInjective (T.modules A) J (op n)⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem evaluateModule_mate {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (n : ℕ) :
    mateEquiv ((f.moduleAdjunction A).whiskerRight ℕᵒᵖ) (f.moduleAdjunction A)
      (TwoSquare.mk _ _ _ _ (f.evaluateModulePullIso A n).symm.hom) =
      (Iso.refl (f.towerModulePush A ⋙ V.evaluateModule A n)).hom := by
  refine NatTrans.ext (funext fun M ↦ ?_)
  simp only [mateEquiv_apply, TwoSquare.mk, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app, Iso.refl_hom,
    NatTrans.id_app, Functor.comp_obj, Functor.comp_map, Category.id_comp]
  dsimp only [Morphism.evaluateModulePullIso, NatIso.ofComponents_hom_app, Iso.refl_hom]
  erw [(f.modulePush A).map_id, Category.id_comp]
  change (f.moduleAdjunction A).unit.app ((f.modulePush A).obj (M.obj (op n))) ≫
    (f.modulePush A).map ((((f.moduleAdjunction A).whiskerRight ℕᵒᵖ).counit.app M).app
      (op n)) = 𝟙 _
  rw [Adjunction.whiskerRight_counit_app_app]
  exact (f.moduleAdjunction A).right_triangle_components _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The evaluation/direct-image comparison is the mate of the evaluation/inverse-image
comparison. -/
theorem Morphism.evaluatePushIso_hom_eq_mate {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (n : ℕ) :
    (f.evaluatePushIso A n).hom =
      mateEquiv (f.towerAdjunction A) (f.adj A)
        (TwoSquare.mk _ _ _ _ (f.evaluatePullIso A n).inv) := by
  let Gt := f.towerModulePush A
  let EV := V.evaluateModule A n
  let EU := U.evaluateModule A n
  let G := f.modulePush A
  let e : Gt ⋙ EV ≅ EU ⋙ G := Iso.refl _
  let c := (Functor.rightDerivedFunctorCompMapDerivedCategoryIso Gt EV).symm ≪≫
    Functor.rightDerivedFunctorNatIso e ≪≫ Functor.rightDerivedFunctorCompIso EU G ≪≫
      Functor.isoWhiskerRight EU.rightDerivedFunctorIsoMapDerivedCategory G.rightDerivedFunctor
  have hc : f.evaluatePushIso_normalized A n c := by
    intro P
    have h := AlgebraicGeometry.ProEtale.StrictTower.ConstantNormalization.squareComparison_unit
      Gt EU EV G e ((HomotopyCategory.quotient _ (.up ℤ)).obj P)
    erw [AlgebraicGeometry.ProEtale.StrictTower.ConstantNormalization.factorsh_hom,
      AlgebraicGeometry.ProEtale.StrictTower.ConstantNormalization.factorsh_hom] at h
    simp only [e, Iso.refl_hom, NatTrans.mapHomotopyCategory_id, NatTrans.id_app] at h
    erw [DerivedCategory.Qh.map_id, Category.id_comp] at h
    exact h
  have hcu : c = f.evaluatePushIso A n :=
    (f.evaluatePushIso_existsUnique A n).unique hc
      (f.evaluatePushIso_existsUnique A n).exists.choose_spec
  rw [← hcu]
  have hm := AlgebraicGeometry.ProEtale.StrictTower.ConstantNormalization.squareComparison_eq_mate
    Gt EU EV G (f.towerModulePull A) (f.modulePull A)
    ((f.moduleAdjunction A).whiskerRight ℕᵒᵖ) (f.moduleAdjunction A)
    (f.evaluateModulePullIso A n).symm e (evaluateModule_mate f A n)
  refine hm.trans ?_
  congr 2
  simp only [Morphism.evaluatePullIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapDerivedCategoryNatIso_symm, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
-- The underlying map of the finite module unit is the scalar insertion.
private theorem finiteModuleAdjunction_unit_underlying (T : Site.{u}) (A : Type u)
    [CommRing A] (I : Ideal A) (n : ℕ) (M : T.modules A) :
    (ConstantCompletion.underlying (T.ring A)).map
        ((T.finiteModuleAdjunction A I n).unit.app M) =
      ConstantCompletion.insertion (ConstantCompletion.quotient T.topology A I n) M := by
  have h := (T.finiteModuleAdjunction_existsUnique A I n).exists.choose_spec M _ (𝟙 _)
  change (ConstantCompletion.underlying (T.ring A)).map
    ((T.finiteModuleAdjunction A I n).homEquiv _ _ (𝟙 _)) = _ ≫ _ at h
  rw [Adjunction.homEquiv_unit] at h
  erw [Functor.map_id, Category.comp_id, Functor.map_id, Category.comp_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary finite inverse-image comparison is compatible with the finite module units
and the restriction/inverse-image comparison. -/
private theorem finiteModuleUnit_pull {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (M : V.modules A) :
    (U.finiteModuleAdjunction A I n).unit.app ((f.modulePull A).obj M) ≫
        (ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)).map
          ((ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n).hom.app
            M) =
      (f.modulePull A).map ((V.finiteModuleAdjunction A I n).unit.app M) ≫
        (f.finiteModuleRestrictionPullIso A I n).hom.app
          ((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)).obj M) := by
  apply (ConstantCompletion.underlying (U.ring A)).map_injective
  have := constantPullInsertion_isIso f A M
  rw [← cancel_epi (ConstantCompletion.pullInsertion f.algebra
    (ConstantCompletion.constantMap f.algebra A) M)]
  have ho := (ConstantCompletion.ordinaryFinitePull_existsUnique f.algebra f.direct
    f.adjunction A I n).exists.choose_spec M
  change _ ≫ _ ≫ (ConstantCompletion.underlying _).map
    ((ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n).hom.app
      M) = _ at ho
  have hr := (f.finiteModuleRestrictionPullIso_existsUnique A I n).exists.choose_spec
    ((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)).obj M)
  change _ ≫ (ConstantCompletion.underlying _).map
    ((f.finiteModuleRestrictionPullIso A I n).hom.app _) = _ at hr
  have hn := pullInsertion_naturality f A ((V.finiteModuleAdjunction A I n).unit.app M)
  dsimp only [Functor.id_obj, Functor.comp_obj] at hn
  simp only [Functor.map_comp]
  rw [finiteModuleAdjunction_unit_underlying]
  slice_rhs 1 2 => rw [← hn]
  rw [finiteModuleAdjunction_unit_underlying, Category.assoc]
  erw [hr]
  exact ho

section ReductionEvaluation

attribute [local semireducible] ConstantCompletion.reductionTower

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- At the module level, the restriction/inverse-image comparison on a reduction is the strict
reduction comparison followed by the ordinary finite inverse-image comparison. -/
private theorem finiteModuleRestrictionPullIso_reduction {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (M : V.modules A) :
    (f.finiteModuleRestrictionPullIso A I n).hom.app
        ((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)).obj M) =
      ((f.moduleReductionPullIso A I).hom.app M).app (op n) ≫
        (ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)).map
          ((ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n).hom.app
            M) := by
  apply reductionPull_hom_ext f A I n M
  have ho := (ConstantCompletion.ordinaryFinitePull_existsUnique f.algebra f.direct
    f.adjunction A I n).exists.choose_spec M
  change _ ≫ _ ≫ (ConstantCompletion.underlying _).map
    ((ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n).hom.app
      M) = _ at ho
  have hr := (f.finiteModuleRestrictionPullIso_existsUnique A I n).exists.choose_spec
    ((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)).obj M)
  change _ ≫ (ConstantCompletion.underlying _).map
    ((f.finiteModuleRestrictionPullIso A I n).hom.app _) = _ at hr
  have hm := (f.moduleReductionPullIso_existsUnique A I).exists.choose_spec M n
  change _ ≫ _ ≫ (ConstantCompletion.underlying _).map
    (((f.moduleReductionPullIso A I).hom.app M).app (op n)) = _ at hm
  erw [hr, Functor.map_comp, reassoc_of% hm, ho]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
-- `finiteModuleRestrictionPullIso_reduction` with the evaluation comparisons made explicit.
private theorem finiteModuleRestrictionPullIso_evaluation {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (M : V.modules A) :
    (f.modulePull A).map ((ConstantCompletion.quotientEvaluationIso V.topology A I n).hom.app M) ≫
      (f.finiteModuleRestrictionPullIso A I n).hom.app
        ((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)).obj M) =
      ((f.moduleReductionPullIso A I).hom.app M).app (op n) ≫
        (ConstantCompletion.quotientEvaluationIso U.topology A I n).hom.app
          ((f.modulePull A).obj M) ≫
        (ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)).map
          ((ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n).hom.app
            M) := by
  simp only [ConstantCompletion.quotientEvaluationIso, Iso.refl_hom, NatTrans.id_app]
  erw [Functor.map_id, Category.id_comp, Category.id_comp]
  exact finiteModuleRestrictionPullIso_reduction f A I n M

end ReductionEvaluation

-- The finite evaluation comparison of complexes is degreewise the module comparison.
private theorem quotientEvaluationComplexIso_hom_app_f (T : Site.{u}) (A : Type u)
    [CommRing A] (I : Ideal A) (n : ℕ) (P : CochainComplex (T.modules A) ℤ) (q : ℤ) :
    ((ConstantCompletion.quotientEvaluationComplexIso T.topology A I n).hom.app P).f q =
      (ConstantCompletion.quotientEvaluationIso T.topology A I n).hom.app (P.X q) := by
  unfold ConstantCompletion.quotientEvaluationComplexIso ConstantCompletion.mapComplexSquare
  exact NatIso.mapHomologicalComplex_hom_app_f _ _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The complex-level form of `finiteModuleRestrictionPullIso_reduction`. -/
private theorem evaluationComplex_reduction {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (P : CochainComplex (V.modules A) ℤ) :
    (NatTrans.mapHomologicalComplex (f.evaluateModulePullIso A n).hom (.up ℤ)).app
        (((ConstantCompletion.reductionTower V.topology A I false).mapHomologicalComplex
          (.up ℤ)).obj P) ≫
      ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
        ((ConstantCompletion.quotientEvaluationComplexIso V.topology A I n).hom.app P) ≫
      (NatTrans.mapHomologicalComplex (f.finiteModuleRestrictionPullIso A I n).hom
        (.up ℤ)).app (((ConstantCompletion.change
          (ConstantCompletion.quotient V.topology A I n)).mapHomologicalComplex (.up ℤ)).obj P) =
      ((U.evaluateModule A n).mapHomologicalComplex (.up ℤ)).map
        ((f.moduleReductionPullComplexIso A I).hom.app P) ≫
      (ConstantCompletion.quotientEvaluationComplexIso U.topology A I n).hom.app
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)).mapHomologicalComplex
        (.up ℤ)).map ((ConstantCompletion.mapComplexSquare (f.modulePull A)
          (ConstantCompletion.change (ConstantCompletion.quotient U.topology A I n))
          (ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n))
          (f.modulePull (quotientRing A I n))
          (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)).hom.app
            P) := by
  ext q : 1
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, quotientEvaluationComplexIso_hom_app_f,
    Morphism.moduleReductionPullComplexIso_hom_app_f, ConstantCompletion.mapComplexSquare,
    NatIso.mapHomologicalComplex_hom_app_f, Morphism.evaluateModulePullIso,
    NatIso.ofComponents_hom_app, Iso.refl_hom]
  erw [Category.id_comp]
  exact finiteModuleRestrictionPullIso_evaluation f A I n (P.X q)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The finite reduction/inverse-image comparison is compatible with the finite units and
the finite restriction/inverse-image comparison. -/
private theorem finitePullIso_unit {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (x : V.derived A) :
    (U.finiteAdjunction A I n).unit.app ((f.pull A).obj x) ≫
        (U.finiteRestriction A I n).map ((f.finitePullIso A I n).hom.app x) =
      (f.pull A).map ((V.finiteAdjunction A I n).unit.app x) ≫
        (f.finiteRestrictionPullIso A I n).hom.app ((V.finiteReduction A I n).obj x) := by
  let cV := ConstantCompletion.quotient V.topology A I n
  let cU := ConstantCompletion.quotient U.topology A I n
  let := (siteRestrictScalars_exact cV).1
  let := (siteRestrictScalars_exact cV).2
  let := (siteRestrictScalars_exact cU).1
  let := (siteRestrictScalars_exact cU).2
  let α : f.pull A ⟶ V.finiteReduction A I n ⋙ f.pull (quotientRing A I n) ⋙
      U.finiteRestriction A I n :=
    Functor.whiskerLeft (f.pull A) (U.finiteAdjunction A I n).unit ≫
      Functor.whiskerRight (f.finitePullIso A I n).hom (U.finiteRestriction A I n)
  let β : f.pull A ⟶ V.finiteReduction A I n ⋙ f.pull (quotientRing A I n) ⋙
      U.finiteRestriction A I n :=
    Functor.whiskerRight (V.finiteAdjunction A I n).unit (f.pull A) ≫
      Functor.whiskerLeft (V.finiteReduction A I n) (f.finiteRestrictionPullIso A I n).hom
  suffices hαβ : α = β from congr_app hαβ x
  refine ConstantCompletion.resolving_nat_ext
    (fun K : CochainComplex (V.modules A) ℤ ↦
      K.IsAcyclicTensorKFlat ∧ ∀ q : ℤ, (K.X q).IsFlat)
    (V.flat_kFlat_resolution A) α β (fun P hP ↦ ?_)
  have hfP := ConstantCompletion.pull_flat_kFlat f.algebra f.direct f.adjunction
    (ConstantCompletion.constantMap f.algebra A) P hP.1 hP.2
  have : IsIso ((ConstantCompletion.extendComparison cV).app P) :=
    (ConstantCompletion.derivedExtension cV).computation P
      ((Site.isAcyclicTensorKFlat_iff P).1 hP.1)
  have hfPI := (f.finitePullIso_existsUnique A I n).exists.choose_spec P hP.1 hP.2
  have hU := (U.finiteAdjunction_existsUnique A I n).exists.choose_spec _ hfP.1
  have hV := (V.finiteAdjunction_existsUnique A I n).exists.choose_spec P hP.1
  dsimp only [pullSquareFormula] at hfPI
  dsimp only [α, β, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  change (U.finiteReduction A I n).map _ ≫ _ ≫ _ =
    (f.finitePullIso A I n).hom.app _ ≫ _ ≫ _ at hfPI
  change (U.finiteAdjunction A I n).unit.app _ ≫ _ = _ at hU
  change (V.finiteAdjunction A I n).unit.app _ ≫ _ = _ at hV
  let N := ((ConstantCompletion.change cV).mapHomologicalComplex (.up ℤ)).obj P
  have hM : (NatTrans.mapHomologicalComplex (U.finiteModuleAdjunction A I n).unit (.up ℤ)).app
        (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj P) ≫
        ((ConstantCompletion.res cU).mapHomologicalComplex (.up ℤ)).map
          ((ConstantCompletion.mapComplexSquare (f.modulePull A) (ConstantCompletion.change cU)
            (ConstantCompletion.change cV) (f.modulePull (quotientRing A I n))
            (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)).hom.app
              P) =
      ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex (V.finiteModuleAdjunction A I n).unit (.up ℤ)).app
            P) ≫
        (NatTrans.mapHomologicalComplex (f.finiteModuleRestrictionPullIso A I n).hom
          (.up ℤ)).app N := by
    ext q : 1
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      Functor.mapHomologicalComplex_map_f, ConstantCompletion.mapComplexSquare,
      NatIso.mapHomologicalComplex_hom_app_f]
    exact finiteModuleUnit_pull f A I n (P.X q)
  have hR := Functor.mapDerivedCategorySquareIso_hom_app_factors _ _ _ _
    (f.finiteModuleRestrictionPullIso A I n) N
  change (f.finiteRestrictionPullIso A I n).hom.app _ ≫ _ ≫ _ = _ at hR
  let fnFac := (f.modulePull (quotientRing A I n)).mapDerivedCategoryFactors
  let rU := (ConstantCompletion.res cU).mapDerivedCategoryFactors
  have e2 := (U.finiteAdjunction A I n).unit.naturality
    ((f.modulePull A).mapDerivedCategoryFactors.hom.app P)
  have e3 := rU.inv.naturality ((ConstantCompletion.mapComplexSquare (f.modulePull A)
    (ConstantCompletion.change cU) (ConstantCompletion.change cV)
    (f.modulePull (quotientRing A I n))
    (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)).hom.app P)
  have e4 := (f.finiteRestrictionPullIso A I n).hom.naturality
    ((ConstantCompletion.extendComparison cV).app P)
  have e5 := (f.modulePull A).mapDerivedCategoryFactors.hom.naturality
    ((NatTrans.mapHomologicalComplex (V.finiteModuleAdjunction A I n).unit (.up ℤ)).app P)
  rw [← cancel_mono ((U.finiteRestriction A I n).map
    ((f.pull (quotientRing A I n)).map ((ConstantCompletion.extendComparison cV).app P) ≫
      fnFac.hom.app N) ≫ rU.hom.app (((f.modulePull (quotientRing A I n)).mapHomologicalComplex
        (.up ℤ)).obj N))]
  trans (f.modulePull A).mapDerivedCategoryFactors.hom.app P ≫
    DerivedCategory.Q.map (((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
      ((NatTrans.mapHomologicalComplex (V.finiteModuleAdjunction A I n).unit (.up ℤ)).app P)) ≫
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
      (f.finiteModuleRestrictionPullIso A I n).hom (.up ℤ)).app N)
  · simp only [Category.assoc]
    erw [← Functor.map_comp_assoc (U.finiteRestriction A I n), ← hfPI]
    simp only [Functor.map_comp, Category.assoc]
    erw [← reassoc_of% e2, reassoc_of% hU, ← reassoc_of% e3, Iso.inv_hom_id_app,
      Category.comp_id]
    erw [← DerivedCategory.Q.map_comp, hM, DerivedCategory.Q.map_comp]
  · symm
    simp only [Functor.map_comp, Category.assoc]
    erw [← reassoc_of% e4, hR, ← (f.pull A).map_comp_assoc, hV]
    have h6 : (f.pull A).map ((ConstantCompletion.resFactors cV).hom.app N) ≫
        (f.modulePull A).mapDerivedCategory.map
          ((ConstantCompletion.res cV).mapDerivedCategoryFactors.hom.app N) = 𝟙 _ := by
      rw [← Functor.map_comp]
      dsimp only [ConstantCompletion.resFactors, Iso.symm_hom]
      erw [Iso.inv_hom_id_app]
      exact Functor.map_id _ _
    simp only [Functor.map_comp, Category.assoc]
    erw [reassoc_of% h6, reassoc_of% e5]
    rfl

/-- The finite restriction/inverse-image comparison is the mate of the finite
reduction/inverse-image comparison under the finite scalar-extension adjunctions.
Source: Stacks 06YY, 0E48. -/
theorem Morphism.finiteRestrictionPullIso_hom_eq_mate {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    (f.finiteRestrictionPullIso A I n).hom =
      mateEquiv (V.finiteAdjunction A I n) (U.finiteAdjunction A I n)
        (TwoSquare.mk _ _ _ _ (f.finitePullIso A I n).hom) := by
  apply (Equiv.symm_apply_eq _).mp
  refine NatTrans.ext (funext fun x ↦ ?_)
  apply ((U.finiteAdjunction A I n).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h := unit_mateEquiv_symm (V.finiteAdjunction A I n) (U.finiteAdjunction A I n)
    (TwoSquare.mk _ _ _ _ (f.finiteRestrictionPullIso A I n).hom) x
  exact h.symm.trans (finitePullIso_unit f A I n x).symm

/-- The finite restriction/direct-image comparison is the mate of the finite
restriction/inverse-image comparison. -/
theorem Morphism.finiteRestrictionPushIso_inv_eq_mate {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    (f.finiteRestrictionPushIso A I n).inv =
      mateEquiv (f.adj (quotientRing A I n)) (f.adj A)
        (TwoSquare.mk _ _ _ _ (f.finiteRestrictionPullIso A I n).hom) := by
  rw [f.finiteRestrictionPullIso_hom_eq_mate A I n]
  exact (iterated_mateEquiv_conjugateEquiv (V.finiteAdjunction A I n)
    (U.finiteAdjunction A I n) (f.adj A) (f.adj (quotientRing A I n))
    (TwoSquare.mk _ _ _ _ (f.finitePullIso A I n).hom)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
-- The source half of `Morphism.reductionPullIso_evaluation` on a flat-term K-flat complex.
private theorem reductionPullIso_evaluation_source {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (P : CochainComplex (V.modules A) ℤ)
    (hP : P.IsAcyclicTensorKFlat ∧ ∀ q : ℤ, (P.X q).IsFlat) :
    letI := (siteRestrictScalars_exact (ConstantCompletion.quotient U.topology A I n)).1
    letI := (siteRestrictScalars_exact (ConstantCompletion.quotient U.topology A I n)).2
    ((f.evaluatePullIso A n).hom.app ((V.reduction A I).obj (DerivedCategory.Q.obj P)) ≫
        (f.pull A).map ((V.finiteEvaluationIso A I n).hom.app (DerivedCategory.Q.obj P)) ≫
        (f.finiteRestrictionPullIso A I n).hom.app
          ((V.finiteReduction A I n).obj (DerivedCategory.Q.obj P))) ≫
      (U.finiteRestriction A I n).map
          ((f.pull (quotientRing A I n)).map ((ConstantCompletion.extendComparison
            (ConstantCompletion.quotient V.topology A I n)).app P) ≫
          (f.modulePull (quotientRing A I n)).mapDerivedCategoryFactors.hom.app
            (((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)
              ).mapHomologicalComplex (.up ℤ)).obj P)) ≫
        (ConstantCompletion.res (ConstantCompletion.quotient U.topology A I n)
          ).mapDerivedCategoryFactors.hom.app
          (((f.modulePull (quotientRing A I n)).mapHomologicalComplex (.up ℤ)).obj
            (((ConstantCompletion.change (ConstantCompletion.quotient V.topology A I n)
              ).mapHomologicalComplex (.up ℤ)).obj P)) =
    (U.evaluate A n).map
        ((f.towerPull A).map ((ConstantCompletion.quotientPresentation V.topology A I false
          ).comparison.app P)) ≫
      (U.evaluate A n).map ((f.towerModulePull A).mapDerivedCategoryFactors.hom.app
        (((ConstantCompletion.reductionTower V.topology A I false).mapHomologicalComplex
          (.up ℤ)).obj P)) ≫
      (U.evaluateModule A n).mapDerivedCategoryFactors.hom.app
        (((f.towerModulePull A).mapHomologicalComplex (.up ℤ)).obj
          (((ConstantCompletion.reductionTower V.topology A I false).mapHomologicalComplex
            (.up ℤ)).obj P)) ≫
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex (f.evaluateModulePullIso A n).hom (.up ℤ)).app
            (((ConstantCompletion.reductionTower V.topology A I false).mapHomologicalComplex
              (.up ℤ)).obj P) ≫
          ((f.modulePull A).mapHomologicalComplex (.up ℤ)).map
            ((ConstantCompletion.quotientEvaluationComplexIso V.topology A I n).hom.app P) ≫
          (NatTrans.mapHomologicalComplex (f.finiteModuleRestrictionPullIso A I n).hom
            (.up ℤ)).app (((ConstantCompletion.change
              (ConstantCompletion.quotient V.topology A I n)).mapHomologicalComplex
                (.up ℤ)).obj P)) := by
  let cV := ConstantCompletion.quotient V.topology A I n
  let := (siteRestrictScalars_exact cV).1
  let := (siteRestrictScalars_exact cV).2
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient U.topology A I n)).1
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient U.topology A I n)).2
  let T := ((ConstantCompletion.reductionTower V.topology A I false).mapHomologicalComplex
    (.up ℤ)).obj P
  let N := ((ConstantCompletion.change cV).mapHomologicalComplex (.up ℤ)).obj P
  have hEV := (V.finiteEvaluationIso_existsUnique A I n).exists.choose_spec P hP.1 hP.2
  dsimp only [evaluationSquareFormula] at hEV
  change (V.finiteEvaluationIso A I n).hom.app _ ≫ _ = _ at hEV
  have hEP := Functor.mapDerivedCategorySquareIso_hom_app_factors _ _ _ _
    (f.evaluateModulePullIso A n) T
  change (f.evaluatePullIso A n).hom.app _ ≫ _ ≫ _ = _ at hEP
  have hR := Functor.mapDerivedCategorySquareIso_hom_app_factors _ _ _ _
    (f.finiteModuleRestrictionPullIso A I n) N
  change (f.finiteRestrictionPullIso A I n).hom.app _ ≫ _ ≫ _ = _ at hR
  have e4 := (f.finiteRestrictionPullIso A I n).hom.naturality
    ((ConstantCompletion.extendComparison cV).app P)
  have n5 := (f.modulePull A).mapDerivedCategoryFactors.hom.naturality
    ((ConstantCompletion.quotientEvaluationComplexIso V.topology A I n).hom.app P)
  have n6 := (f.evaluatePullIso A n).hom.naturality
    ((ConstantCompletion.quotientPresentation V.topology A I false).comparison.app P)
  have h6 : (f.pull A).map ((ConstantCompletion.resFactors cV).hom.app N) ≫
      (f.modulePull A).mapDerivedCategory.map
        ((ConstantCompletion.res cV).mapDerivedCategoryFactors.hom.app N) = 𝟙 _ := by
    rw [← Functor.map_comp]
    dsimp only [ConstantCompletion.resFactors, Iso.symm_hom]
    erw [Iso.inv_hom_id_app]
    exact Functor.map_id _ _
  simp only [Functor.map_comp, Category.assoc]
  erw [← reassoc_of% e4, hR, ← (f.pull A).map_comp_assoc, hEV]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% h6, reassoc_of% n5, ← reassoc_of% n6, reassoc_of% hEP]

end CategoryTheory.AdicSites
