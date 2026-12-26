/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Constant.ConstantCompletionInverseImageSupplement

/-!
# The target side of the evaluated reduction compatibility

Source: Stacks Project, Tags 0941, 07A4 and 099N.

## Main statements

- `Morphism.reductionPullIso_evaluation_target`: on a flat-term K-flat complex, the target side
  of `Morphism.reductionPullIso_evaluation` is computed by the strict representative map.

## Implementation details

This is one half of the representative computation for `Morphism.reductionPullIso_evaluation`;
it is kept in its own module to bound the memory needed to check it.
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

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On a flat-term K-flat complex, the target side of the evaluated reduction/inverse-image
compatibility, after the finite-coefficient realizations, is the strict representative map. -/
theorem Morphism.reductionPullIso_evaluation_target {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (P : CochainComplex (V.modules A) ℤ)
    (hP : P.IsAcyclicTensorKFlat ∧ ∀ q : ℤ, (P.X q).IsFlat) :
    letI := (siteRestrictScalars_exact (ConstantCompletion.quotient U.topology A I n)).1
    letI := (siteRestrictScalars_exact (ConstantCompletion.quotient U.topology A I n)).2
    ((U.evaluate A n).map ((f.reductionPullIso A I).hom.app (DerivedCategory.Q.obj P)) ≫
        (U.finiteEvaluationIso A I n).hom.app ((f.pull A).obj (DerivedCategory.Q.obj P)) ≫
        (U.finiteRestriction A I n).map ((f.finitePullIso A I n).hom.app
          (DerivedCategory.Q.obj P))) ≫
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
  let cU := ConstantCompletion.quotient U.topology A I n
  let := (siteRestrictScalars_exact cV).1
  let := (siteRestrictScalars_exact cV).2
  let := (siteRestrictScalars_exact cU).1
  let := (siteRestrictScalars_exact cU).2
  have hfP := ConstantCompletion.pull_flat_kFlat f.algebra f.direct f.adjunction
    (ConstantCompletion.constantMap f.algebra A) P hP.1 hP.2
  have hfPI := (f.finitePullIso_existsUnique A I n).exists.choose_spec P hP.1 hP.2
  have hEU := (U.finiteEvaluationIso_existsUnique A I n).exists.choose_spec _ hfP.1 hfP.2
  have hrP := (f.reductionPullIso_existsUnique A I).exists.choose_spec P hP.1 hP.2
  dsimp only [pullSquareFormula, evaluationSquareFormula, comparisonSquareFormula]
    at hfPI hEU hrP
  change (U.finiteReduction A I n).map _ ≫ _ ≫ _ =
    (f.finitePullIso A I n).hom.app _ ≫ _ ≫ _ at hfPI
  change (U.finiteEvaluationIso A I n).hom.app _ ≫ _ = _ at hEU
  change (f.reductionPullIso A I).hom.app _ ≫ _ ≫ _ = _ at hrP
  let γ := ConstantCompletion.mapComplexSquare (f.modulePull A) (ConstantCompletion.change cU)
    (ConstantCompletion.change cV) (f.modulePull (quotientRing A I n))
    (ConstantCompletion.ordinaryFinitePull f.algebra f.direct f.adjunction A I n)
  have hMG := evaluationComplex_reduction f A I n P
  let rU := (ConstantCompletion.res cU).mapDerivedCategoryFactors
  have n1 := (U.finiteEvaluationIso A I n).hom.naturality
    ((f.modulePull A).mapDerivedCategoryFactors.hom.app P)
  have n2 := (U.evaluateModule A n).mapDerivedCategoryFactors.hom.naturality
    ((f.moduleReductionPullComplexIso A I).hom.app P)
  have e3 := rU.inv.naturality (γ.hom.app P)
  have hrP' := congrArg (U.evaluate A n).map hrP
  simp only [Functor.map_comp] at hrP'
  erw [hMG]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc (U.finiteRestriction A I n), ← hfPI]
  simp only [Functor.map_comp, Category.assoc]
  erw [← reassoc_of% n1, reassoc_of% hEU, ← reassoc_of% e3, Iso.inv_hom_id_app,
    Category.comp_id]
  dsimp only [Functor.comp_map, Functor.comp_obj] at n2
  rw [reassoc_of% hrP', reassoc_of% n2]

end CategoryTheory.AdicSites
