/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonTarget
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ConstantCompletionCore
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Constant.ConstantCompletionInverseImageSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoFactors
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.MateConjugateComp

/-!
# Evaluation of the strict projection comparison

Source: Stacks Project, Tags 0941, 07A4, 099N, 0B56 and 0E48.

## Main statements

- `Morphism.reductionPullIso_evaluation`: the evaluated reduction/inverse-image comparison is
  the finite-coefficient inverse-image comparison.
- `Morphism.towerProjection_evaluation`: the evaluated strict projection map is the finite
  projection map.
- `projectionComparison_evaluation`: the evaluated projection comparison is the finite
  projection comparison.

## Implementation details

The first statement is checked on flat-term K-flat representatives, where all comparisons
are given by their normalizations; the other two follow from it by adjunct calculations.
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

/-- The reduction/inverse-image comparison, evaluated at level n, is the finite
coefficient inverse-image comparison under the evaluation and finite-restriction
comparisons.
Source: Stacks 0941, 07A4, 099N. -/
theorem Morphism.reductionPullIso_evaluation {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (M : V.derived A) :
    (U.evaluate A n).map ((f.reductionPullIso A I).inv.app M) ≫
        (f.evaluatePullIso A n).hom.app ((V.reduction A I).obj M) ≫
        (f.pull A).map ((V.finiteEvaluationIso A I n).hom.app M) ≫
        (f.finiteRestrictionPullIso A I n).hom.app ((V.finiteReduction A I n).obj M) =
      (U.finiteEvaluationIso A I n).hom.app ((f.pull A).obj M) ≫
        (U.finiteRestriction A I n).map ((f.finitePullIso A I n).hom.app M) := by
  let cV := ConstantCompletion.quotient V.topology A I n
  let cU := ConstantCompletion.quotient U.topology A I n
  let := (siteRestrictScalars_exact cV).1
  let := (siteRestrictScalars_exact cV).2
  let := (siteRestrictScalars_exact cU).1
  let := (siteRestrictScalars_exact cU).2
  let α : (f.pull A ⋙ U.reduction A I) ⋙ U.evaluate A n ⟶
      V.finiteReduction A I n ⋙ f.pull (quotientRing A I n) ⋙ U.finiteRestriction A I n :=
    Functor.whiskerRight (f.reductionPullIso A I).inv (U.evaluate A n) ≫
      Functor.whiskerLeft (V.reduction A I) (f.evaluatePullIso A n).hom ≫
      Functor.whiskerRight (V.finiteEvaluationIso A I n).hom (f.pull A) ≫
      Functor.whiskerLeft (V.finiteReduction A I n) (f.finiteRestrictionPullIso A I n).hom
  let β : (f.pull A ⋙ U.reduction A I) ⋙ U.evaluate A n ⟶
      V.finiteReduction A I n ⋙ f.pull (quotientRing A I n) ⋙ U.finiteRestriction A I n :=
    Functor.whiskerLeft (f.pull A) (U.finiteEvaluationIso A I n).hom ≫
      Functor.whiskerRight (f.finitePullIso A I n).hom (U.finiteRestriction A I n)
  suffices hαβ : α = β from congr_app hαβ M
  refine ConstantCompletion.resolving_nat_ext
    (fun K : CochainComplex (V.modules A) ℤ ↦
      K.IsAcyclicTensorKFlat ∧ ∀ q : ℤ, (K.X q).IsFlat)
    (V.flat_kFlat_resolution A) α β (fun P hP ↦ ?_)
  have : IsIso ((ConstantCompletion.extendComparison cV).app P) :=
    (ConstantCompletion.derivedExtension cV).computation P
      ((Site.isAcyclicTensorKFlat_iff P).1 hP.1)
  dsimp only [α, β, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [← cancel_epi ((U.evaluate A n).map ((f.reductionPullIso A I).hom.app
    (DerivedCategory.Q.obj P)))]
  erw [← (U.evaluate A n).map_comp_assoc, Iso.hom_inv_id_app, (U.evaluate A n).map_id,
    Category.id_comp]
  rw [← cancel_mono ((U.finiteRestriction A I n).map
    ((f.pull (quotientRing A I n)).map ((ConstantCompletion.extendComparison cV).app P) ≫
      (f.modulePull (quotientRing A I n)).mapDerivedCategoryFactors.hom.app
        (((ConstantCompletion.change cV).mapHomologicalComplex (.up ℤ)).obj P)) ≫
      (ConstantCompletion.res cU).mapDerivedCategoryFactors.hom.app
        (((f.modulePull (quotientRing A I n)).mapHomologicalComplex (.up ℤ)).obj
          (((ConstantCompletion.change cV).mapHomologicalComplex (.up ℤ)).obj P)))]
  exact (reductionPullIso_evaluation_source f A I n P hP).trans
    (f.reductionPullIso_evaluation_target A I n P hP).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The level-n evaluation of the strict projection map is the finite projection map,
under the evaluation and finite-restriction comparisons. -/
theorem Morphism.towerProjection_evaluation {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (K : U.derived A) :
    (V.evaluate A n).map (f.towerProjection A I K) ≫
        (f.evaluatePushIso A n).hom.app ((U.reduction A I).obj K) ≫
        (f.push A).map ((U.finiteEvaluationIso A I n).hom.app K) ≫
        (f.finiteRestrictionPushIso A I n).hom.app ((U.finiteReduction A I n).obj K) =
      (V.finiteEvaluationIso A I n).hom.app ((f.push A).obj K) ≫
        (V.finiteRestriction A I n).map (f.finiteProjection A I n K) := by
  let M := (f.push A).obj K
  let a := f.adj A
  let φ := (f.reductionPullIso A I).hom.app M ≫ (U.reduction A I).map (a.counit.app K)
  have hm := (map_homEquiv_comp_mateEquiv_app (f.towerAdjunction A) a
    (TwoSquare.mk _ _ _ _ (f.evaluatePullIso A n).inv)
    ((V.reduction A I).obj M) ((U.reduction A I).obj K) φ).symm
  rw [← f.evaluatePushIso_hom_eq_mate] at hm
  have hs := (map_homEquiv_comp_mateEquiv_app (f.adj (quotientRing A I n)) a
    (TwoSquare.mk _ _ _ _ (f.finiteRestrictionPullIso A I n).hom)
    ((V.finiteReduction A I n).obj M) ((U.finiteReduction A I n).obj K)
    ((f.finitePullIso A I n).inv.app M ≫ (U.finiteReduction A I n).map (a.counit.app K))).symm
  rw [← f.finiteRestrictionPushIso_inv_eq_mate] at hs
  have hg := f.reductionPullIso_evaluation A I n M
  have hn := (U.finiteEvaluationIso A I n).hom.naturality (a.counit.app K)
  have hg' : (U.evaluate A n).map ((f.reductionPullIso A I).hom.app M) ≫
      (U.finiteEvaluationIso A I n).hom.app ((f.pull A).obj M) =
      (f.evaluatePullIso A n).hom.app ((V.reduction A I).obj M) ≫
        (f.pull A).map ((V.finiteEvaluationIso A I n).hom.app M) ≫
        (f.finiteRestrictionPullIso A I n).hom.app ((V.finiteReduction A I n).obj M) ≫
        (U.finiteRestriction A I n).map ((f.finitePullIso A I n).inv.app M) := by
    rw [← cancel_epi ((U.evaluate A n).map ((f.reductionPullIso A I).inv.app M))]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
    rw [reassoc_of% hg, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [Functor.map_id, Category.comp_id]
  apply (cancel_mono ((f.finiteRestrictionPushIso A I n).inv.app
    ((U.finiteReduction A I n).obj K))).mp
  simp only [Category.assoc, Iso.hom_inv_id_app]
  change (V.evaluate A n).map ((f.towerAdjunction A).homEquiv _ _ φ) ≫ _ ≫ _ ≫ 𝟙 _ =
    (V.finiteEvaluationIso A I n).hom.app M ≫ (V.finiteRestriction A I n).map
      ((f.adj (quotientRing A I n)).homEquiv _ _ ((f.finitePullIso A I n).inv.app M ≫
        (U.finiteReduction A I n).map (a.counit.app K))) ≫ _
  rw [Category.comp_id, ← Category.assoc]
  erw [← hm, ← hs]
  rw [← a.homEquiv_naturality_right]
  erw [← a.homEquiv_naturality_left]
  congr 1
  rw [Category.assoc]
  change (f.evaluatePullIso A n).inv.app _ ≫ (U.evaluate A n).map φ ≫
      (U.finiteEvaluationIso A I n).hom.app K = (f.pull A).map _ ≫
    (f.finiteRestrictionPullIso A I n).hom.app _ ≫ _
  simp only [φ, Functor.map_comp, Category.assoc]
  erw [hn, reassoc_of% hg', Iso.inv_hom_id_app_assoc]
  rfl

/-- The level-n evaluation of the projection comparison is the finite projection
comparison, under the canonical finite-coefficient realizations.
Source: Stacks 0941, 0B56, 0E48. -/
theorem projectionComparison_evaluation {f : Morphism Y X} {g : Morphism Y Y'}
    (A : Type u) [CommRing A] (I : Ideal A) (K : X.derived A) (n : ℕ) :
    (Y'.evaluate A n).map (projectionComparison (f := f) (g := g) A I K) ≫
        (finiteSourceIso (f := f) (g := g) A I n K).hom =
      (Y'.finiteEvaluationIso A I n).hom.app ((g.pull A).obj ((f.push A).obj K)) ≫
        (Y'.finiteRestriction A I n).map
          (finiteProjectionComparison (f := f) (g := g) A I n K) := by
  let M := (f.push A).obj K
  have hF := congrArg (g.pull A).map (f.towerProjection_evaluation A I n K)
  simp only [Functor.map_comp] at hF
  have hp := (g.evaluatePullIso A n).hom.naturality (f.towerProjection A I K)
  have hr := (g.finiteRestrictionPullIso A I n).hom.naturality (f.finiteProjection A I n K)
  have hG := g.reductionPullIso_evaluation A I n M
  dsimp only [projectionComparison, finiteSourceIso, finiteProjectionComparison]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  erw [reassoc_of% hp, reassoc_of% hF, hr, reassoc_of% hG]
  rfl

end CategoryTheory.AdicSites
