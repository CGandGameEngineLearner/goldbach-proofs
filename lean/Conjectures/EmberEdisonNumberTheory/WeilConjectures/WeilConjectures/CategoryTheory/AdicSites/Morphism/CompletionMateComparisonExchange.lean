/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonEvaluation
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedCategory.IsIsoEvaluation
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonComplete
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonProjection
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareCube

/-!
# The completed-adjunction mate and the strict tower mate

Source: Stacks Project, Tags 099M, 099N, 0E48, 0941, 0B56 and 0944.

## Main statements

- `towerExchange_evaluation`: the evaluated strict tower exchange is the ordinary exchange
  over `A/I^(n+1)`.
- `projectionComparison_isIso`: with perfect quotients the projection comparison is invertible.
- `completionMateComparison`: invertibility, the two finite-coefficient formulas and the
  natural equality of the completed and strict tower mates.

## Implementation details

The tower exchange is compared with the ordinary exchange over `A` by evaluation, and the
latter with the ordinary exchange over `A/I^(n+1)` by finite scalar restriction. Both steps
are adjunct calculations using the counit description of a mate.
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
/-- Evaluation identifies the strict tower square with the ordinary derived square. -/
private theorem towerSquare_evaluation
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (n : ℕ) (T : Y.towerDerived A) :
    (k.evaluatePullIso A n).hom.app ((g.towerPull A).obj T) ≫
        (k.pull A).map ((g.evaluatePullIso A n).hom.app T) ≫
        (derivedSquare sq A).hom.app ((Y.evaluate A n).obj T) =
      (X'.evaluate A n).map ((towerSquare sq A).hom.app T) ≫
        (h.evaluatePullIso A n).hom.app ((f.towerPull A).obj T) ≫
        (h.pull A).map ((f.evaluatePullIso A n).hom.app T) := by
  have hm : (g.towerModulePull A).isoWhiskerLeft (k.evaluateModulePullIso A n) ≪≫
      Functor.isoWhiskerRight (g.evaluateModulePullIso A n) (k.modulePull A) ≪≫
        (Y.evaluateModule A n).isoWhiskerLeft (moduleSquare sq A) =
      Functor.isoWhiskerRight (towerModuleSquare sq A) (X'.evaluateModule A n) ≪≫
        (f.towerModulePull A).isoWhiskerLeft (h.evaluateModulePullIso A n) ≪≫
          Functor.isoWhiskerRight (f.evaluateModulePullIso A n) (h.modulePull A) := by
    ext M
    simp [Morphism.evaluateModulePullIso, towerModuleSquare]
  exact Functor.mapDerivedCategorySquareIso_cube (k.evaluateModulePullIso A n)
    (g.evaluateModulePullIso A n) (h.evaluateModulePullIso A n) (f.evaluateModulePullIso A n)
    (towerModuleSquare sq A) (moduleSquare sq A) hm T

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The level-n evaluation of the tower exchange is the ordinary exchange over `A`. -/
private theorem towerExchange_evaluate
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (n : ℕ) (T : X.towerDerived A) :
    (Y'.evaluate A n).map ((towerExchange sq A).app T) ≫
        (k.evaluatePushIso A n).hom.app ((h.towerPull A).obj T) ≫
        (k.push A).map ((h.evaluatePullIso A n).hom.app T) =
      (g.evaluatePullIso A n).hom.app ((f.towerPush A).obj T) ≫
        (g.pull A).map ((f.evaluatePushIso A n).hom.app T) ≫
        (ordinaryExchange sq A).app ((X.evaluate A n).obj T) := by
  have h1 := mateEquiv_counit (k.towerAdjunction A) (k.adj A)
    (TwoSquare.mk _ _ _ _ (k.evaluatePullIso A n).inv) ((h.towerPull A).obj T)
  rw [← k.evaluatePushIso_hom_eq_mate] at h1
  have h2 := mateEquiv_counit (f.towerAdjunction A) (k.towerAdjunction A)
    (TwoSquare.mk _ _ _ _ (towerSquare sq A).hom) T
  have h3 := mateEquiv_counit (f.adj A) (k.adj A)
    (TwoSquare.mk _ _ _ _ (derivedSquare sq A).hom) ((X.evaluate A n).obj T)
  have h4 := mateEquiv_counit (f.towerAdjunction A) (f.adj A)
    (TwoSquare.mk _ _ _ _ (f.evaluatePullIso A n).inv) T
  rw [← f.evaluatePushIso_hom_eq_mate] at h4
  have hc := towerSquare_evaluation sq A n ((f.towerPush A).obj T)
  apply ((k.adj A).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have hp := (h.evaluatePullIso A n).hom.naturality ((f.towerAdjunction A).counit.app T)
  have hd := (derivedSquare sq A).hom.naturality ((f.evaluatePushIso A n).hom.app T)
  trans (k.evaluatePullIso A n).inv.app ((g.towerPull A).obj ((f.towerPush A).obj T)) ≫
    (X'.evaluate A n).map ((towerSquare sq A).hom.app ((f.towerPush A).obj T)) ≫
    (h.evaluatePullIso A n).hom.app ((f.towerPull A).obj ((f.towerPush A).obj T)) ≫
    (h.pull A).map ((X.evaluate A n).map ((f.towerAdjunction A).counit.app T))
  · erw [Adjunction.counit_naturality, reassoc_of% h1,
      (k.evaluatePullIso A n).inv.naturality_assoc]
    congr 1
    erw [← (X'.evaluate A n).map_comp_assoc, h2]
    rw [Functor.map_comp, Category.assoc]
    erw [hp]
    rfl
  · have hc' : (k.pull A).map ((g.evaluatePullIso A n).hom.app ((f.towerPush A).obj T)) ≫
        (derivedSquare sq A).hom.app ((Y.evaluate A n).obj ((f.towerPush A).obj T)) =
        (k.evaluatePullIso A n).inv.app ((g.towerPull A).obj ((f.towerPush A).obj T)) ≫
          (X'.evaluate A n).map ((towerSquare sq A).hom.app ((f.towerPush A).obj T)) ≫
          (h.evaluatePullIso A n).hom.app ((f.towerPull A).obj ((f.towerPush A).obj T)) ≫
          (h.pull A).map ((f.evaluatePullIso A n).hom.app ((f.towerPush A).obj T)) := by
      rw [← cancel_epi ((k.evaluatePullIso A n).hom.app _), Iso.hom_inv_id_app_assoc]
      exact hc
    symm
    erw [h3, reassoc_of% hd]
    erw [← (h.pull A).map_comp, h4, reassoc_of% hc']
    simp only [Functor.map_comp]
    erw [← (h.pull A).map_comp_assoc, Iso.hom_inv_id_app, (h.pull A).map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary module squares over `A` and over `A/I^(n+1)` agree under finite scalar
restriction. -/
private theorem moduleSquare_restriction
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    Functor.isoWhiskerRight (g.finiteModuleRestrictionPullIso A I n) (k.modulePull A) ≪≫
        Functor.isoWhiskerLeft (g.modulePull (quotientRing A I n))
          (k.finiteModuleRestrictionPullIso A I n) ≪≫
        Functor.isoWhiskerRight (moduleSquare sq (quotientRing A I n))
          (ConstantCompletion.res (ConstantCompletion.quotient X'.topology A I n)) =
      Functor.isoWhiskerLeft (ConstantCompletion.res (ConstantCompletion.quotient Y.topology A I n))
          (moduleSquare sq A) ≪≫
        Functor.isoWhiskerRight (f.finiteModuleRestrictionPullIso A I n) (h.modulePull A) ≪≫
        Functor.isoWhiskerLeft (f.modulePull (quotientRing A I n))
          (h.finiteModuleRestrictionPullIso A I n) := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ ?_))
  apply (ConstantCompletion.underlying (X'.ring A)).map_injective
  have := constantPullInsertion_isIso g A
    ((ConstantCompletion.res (ConstantCompletion.quotient Y.topology A I n)).obj M)
  have := constantPullInsertion_isIso k A
    ((g.modulePull A).obj
      ((ConstantCompletion.res (ConstantCompletion.quotient Y.topology A I n)).obj M))
  rw [← cancel_epi (k.inverse.map (ConstantCompletion.pullInsertion g.algebra
      (ConstantCompletion.constantMap g.algebra A)
      ((ConstantCompletion.res (ConstantCompletion.quotient Y.topology A I n)).obj M)) ≫
    ConstantCompletion.pullInsertion k.algebra (ConstantCompletion.constantMap k.algebra A)
      ((g.modulePull A).obj
        ((ConstantCompletion.res (ConstantCompletion.quotient Y.topology A I n)).obj M)))]
  have hsA := (moduleSquare_existsUnique sq A).exists.choose_spec
    ((ConstantCompletion.res (ConstantCompletion.quotient Y.topology A I n)).obj M)
  have hsN := (moduleSquare_existsUnique sq (quotientRing A I n)).exists.choose_spec M
  have hg := (g.finiteModuleRestrictionPullIso_existsUnique A I n).exists.choose_spec M
  have hk := (k.finiteModuleRestrictionPullIso_existsUnique A I n).exists.choose_spec
    ((g.modulePull (quotientRing A I n)).obj M)
  have hf := (f.finiteModuleRestrictionPullIso_existsUnique A I n).exists.choose_spec M
  have hh := (h.finiteModuleRestrictionPullIso_existsUnique A I n).exists.choose_spec
    ((f.modulePull (quotientRing A I n)).obj M)
  have nk := pullInsertion_naturality k A ((g.finiteModuleRestrictionPullIso A I n).hom.app M)
  have nh := pullInsertion_naturality h A ((f.finiteModuleRestrictionPullIso A I n).hom.app M)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.map_comp, Category.assoc]
  change _ ≫ _ ≫ (ConstantCompletion.underlying _).map ((moduleSquare sq A).hom.app _) = _
    at hsA
  change _ ≫ _ ≫ (ConstantCompletion.underlying _).map
    ((moduleSquare sq (quotientRing A I n)).hom.app M) = _ at hsN
  change _ ≫ (ConstantCompletion.underlying _).map
    ((g.finiteModuleRestrictionPullIso A I n).hom.app M) = _ at hg
  change _ ≫ (ConstantCompletion.underlying _).map
    ((k.finiteModuleRestrictionPullIso A I n).hom.app _) = _ at hk
  change _ ≫ (ConstantCompletion.underlying _).map
    ((f.finiteModuleRestrictionPullIso A I n).hom.app M) = _ at hf
  change _ ≫ (ConstantCompletion.underlying _).map
    ((h.finiteModuleRestrictionPullIso A I n).hom.app _) = _ at hh
  dsimp only [Functor.comp_obj] at nk nh
  slice_lhs 2 3 => rw [← nk]
  slice_lhs 1 2 => rw [← Functor.map_comp, hg]
  slice_lhs 2 3 => rw [hk]
  erw [hsN]
  slice_rhs 1 3 => rw [hsA]
  slice_rhs 3 4 => rw [← nh]
  slice_rhs 2 3 => rw [← Functor.map_comp, hf]
  slice_rhs 3 4 => rw [hh]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The derived squares over `A` and over `A/I^(n+1)` agree under finite restriction. -/
private theorem derivedSquare_restriction
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)
    (Z : Y.derived (quotientRing A I n)) :
    (k.pull A).map ((g.finiteRestrictionPullIso A I n).hom.app Z) ≫
        (k.finiteRestrictionPullIso A I n).hom.app ((g.pull (quotientRing A I n)).obj Z) ≫
        (X'.finiteRestriction A I n).map ((derivedSquare sq (quotientRing A I n)).hom.app Z) =
      (derivedSquare sq A).hom.app ((Y.finiteRestriction A I n).obj Z) ≫
        (h.pull A).map ((f.finiteRestrictionPullIso A I n).hom.app Z) ≫
        (h.finiteRestrictionPullIso A I n).hom.app ((f.pull (quotientRing A I n)).obj Z) := by
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient Y.topology A I n)).1
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient Y.topology A I n)).2
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient Y'.topology A I n)).1
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient Y'.topology A I n)).2
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient X.topology A I n)).1
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient X.topology A I n)).2
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient X'.topology A I n)).1
  let := (siteRestrictScalars_exact (ConstantCompletion.quotient X'.topology A I n)).2
  exact (Functor.mapDerivedCategorySquareIso_cube (moduleSquare sq A)
    (f.finiteModuleRestrictionPullIso A I n) (k.finiteModuleRestrictionPullIso A I n)
    (moduleSquare sq (quotientRing A I n)) (g.finiteModuleRestrictionPullIso A I n)
    (h.finiteModuleRestrictionPullIso A I n) (moduleSquare_restriction sq A I n).symm Z).symm


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Finite scalar restriction carries the ordinary exchange over `A/I^(n+1)` to the
ordinary exchange over `A`. -/
private theorem ordinaryExchange_restriction
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)
    (N : X.derived (quotientRing A I n)) :
    (ordinaryExchange sq A).app ((X.finiteRestriction A I n).obj N) ≫
        (k.push A).map ((h.finiteRestrictionPullIso A I n).hom.app N) ≫
        (k.finiteRestrictionPushIso A I n).hom.app ((h.pull (quotientRing A I n)).obj N) =
      (g.pull A).map ((f.finiteRestrictionPushIso A I n).hom.app N) ≫
        (g.finiteRestrictionPullIso A I n).hom.app ((f.push (quotientRing A I n)).obj N) ≫
        (Y'.finiteRestriction A I n).map ((ordinaryExchange sq (quotientRing A I n)).app N) := by
  have h1 := mateEquiv_counit (k.adj (quotientRing A I n)) (k.adj A)
    (TwoSquare.mk _ _ _ _ (k.finiteRestrictionPullIso A I n).hom)
    ((h.pull (quotientRing A I n)).obj N)
  rw [← k.finiteRestrictionPushIso_inv_eq_mate] at h1
  have h2 := mateEquiv_counit (f.adj (quotientRing A I n)) (k.adj (quotientRing A I n))
    (TwoSquare.mk _ _ _ _ (derivedSquare sq (quotientRing A I n)).hom) N
  have h3 := mateEquiv_counit (f.adj A) (k.adj A)
    (TwoSquare.mk _ _ _ _ (derivedSquare sq A).hom) ((X.finiteRestriction A I n).obj N)
  have h4 := mateEquiv_counit (f.adj (quotientRing A I n)) (f.adj A)
    (TwoSquare.mk _ _ _ _ (f.finiteRestrictionPullIso A I n).hom) N
  rw [← f.finiteRestrictionPushIso_inv_eq_mate] at h4
  have hc := derivedSquare_restriction sq A I n ((f.push (quotientRing A I n)).obj N)
  have hr := (h.finiteRestrictionPullIso A I n).hom.naturality
    ((f.adj (quotientRing A I n)).counit.app N)
  have hk := (k.finiteRestrictionPullIso A I n).hom.naturality
    ((ordinaryExchange sq (quotientRing A I n)).app N)
  have hd := (derivedSquare sq A).hom.naturality ((f.finiteRestrictionPushIso A I n).hom.app N)
  rw [← cancel_mono
      ((k.finiteRestrictionPushIso A I n).inv.app ((h.pull (quotientRing A I n)).obj N)),
    Category.assoc, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]
  apply ((k.adj A).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  trans (derivedSquare sq A).hom.app ((f.push A).obj ((X.finiteRestriction A I n).obj N)) ≫
    (h.pull A).map ((f.adj A).counit.app ((X.finiteRestriction A I n).obj N)) ≫
    (h.finiteRestrictionPullIso A I n).hom.app N
  · erw [Adjunction.counit_naturality, reassoc_of% h3]
  · symm
    erw [h1, reassoc_of% hk, ← (X'.finiteRestriction A I n).map_comp, h2,
      (X'.finiteRestriction A I n).map_comp]
    have h4' : (f.pull A).map ((f.finiteRestrictionPushIso A I n).hom.app N) ≫
        (f.finiteRestrictionPullIso A I n).hom.app ((f.push (quotientRing A I n)).obj N) ≫
        (X.finiteRestriction A I n).map ((f.adj (quotientRing A I n)).counit.app N) =
        (f.adj A).counit.app ((X.finiteRestriction A I n).obj N) := by
      erw [← h4, ← (f.pull A).map_comp_assoc, Iso.hom_inv_id_app, (f.pull A).map_id,
        Category.id_comp]
    erw [reassoc_of% hc, ← hr, reassoc_of% hd, ← h4']
    simp only [Functor.map_comp, Category.assoc]
    rfl

/-- With perfect quotient coefficients, the projection comparison is an isomorphism.
Source: Stacks 0941, 0B56, 0E48. -/
theorem projectionComparison_isIso {f : Morphism Y X} {g : Morphism Y Y'}
    (A : Type u) [CommRing A] (I : Ideal A) (hperfect : PerfectQuotients A I)
    (K : X.derived A) : IsIso (projectionComparison (f := f) (g := g) A I K) := by
  refine @DerivedCategory.isIso_of_isIso_evaluation ℕᵒᵖ (Y'.modules A) _ _ _ _
    (Y'.towersHasDerived A) _ _ _ fun n ↦ ?_
  have := f.finiteProjection_isIso A I hperfect n.unop K
  have : IsIso ((Y'.evaluate A n.unop).map (projectionComparison (f := f) (g := g) A I K) ≫
      (finiteSourceIso (f := f) (g := g) A I n.unop K).hom) := by
    rw [projectionComparison_evaluation]
    dsimp only [finiteProjectionComparison]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (finiteSourceIso (f := f) (g := g) A I n.unop K).hom

/-- The level-n evaluation of the tower exchange is the ordinary exchange over
`A/I^(n+1)`, under the canonical finite-coefficient realizations.
Source: Stacks 0941, 0E48. -/
theorem towerExchange_evaluation
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (I : Ideal A) (K : X.derived A)
    (n : ℕ) :
    (Y'.evaluate A n).map ((towerExchange sq A).app ((X.reduction A I).obj K)) ≫
        (finiteTargetIso (h := h) (k := k) A I n K).hom =
      (finiteSourceIso (f := f) (g := g) A I n K).hom ≫
        (Y'.finiteRestriction A I n).map
          ((ordinaryExchange sq (quotientRing A I n)).app
            ((X.finiteReduction A I n).obj K)) := by
  have h1 := towerExchange_evaluate sq A n ((X.reduction A I).obj K)
  have hn := (ordinaryExchange sq A).naturality ((X.finiteEvaluationIso A I n).hom.app K)
  have h2 := ordinaryExchange_restriction sq A I n ((X.finiteReduction A I n).obj K)
  dsimp only [finiteSourceIso, finiteTargetIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  erw [reassoc_of% h1, ← reassoc_of% hn, h2]

/-- The whole-diagram mate comparison, including invertibility and the two finite
coefficient normalization clauses.

Source: ingredient sources Stacks 099M, 099N, 0E48, 0941, 0B56, 0944. -/
theorem completionMateComparison
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (_hperfect : PerfectQuotients A I) :
    (∀ K : X.Complete A I,
      IsIso (projectionComparison (f := f) (g := g) A I K.obj)) ∧
    (∀ (K : X.Complete A I) (n : ℕ),
      (Y'.evaluate A n).map (projectionComparison (f := f) (g := g) A I K.obj) ≫
          (finiteSourceIso (f := f) (g := g) A I n K.obj).hom =
        (Y'.finiteEvaluationIso A I n).hom.app ((g.pull A).obj ((f.push A).obj K.obj)) ≫
          (Y'.finiteRestriction A I n).map
            (finiteProjectionComparison (f := f) (g := g) A I n K.obj)) ∧
    (Functor.whiskerRight (completeExchange sq A I) (ObjectProperty.ι (Y'.IsComplete A I)) ≫
        (comparisonT (h := h) (k := k) A I).hom =
      comparisonS (f := f) (g := g) A I ≫
        Functor.whiskerRight
          (Functor.whiskerLeft (ObjectProperty.ι (X.IsComplete A I) ⋙ X.reduction A I)
            (towerExchange sq A)) (Y'.rlim A)) ∧
    (∀ (K : X.Complete A I) (n : ℕ),
      (Y'.evaluate A n).map ((towerExchange sq A).app ((X.reduction A I).obj K.obj)) ≫
          (finiteTargetIso (h := h) (k := k) A I n K.obj).hom =
        (finiteSourceIso (f := f) (g := g) A I n K.obj).hom ≫
          (Y'.finiteRestriction A I n).map
            ((ordinaryExchange sq (quotientRing A I n)).app
              ((X.finiteReduction A I n).obj K.obj))) := by
  exact ⟨fun K ↦ projectionComparison_isIso A I _hperfect K.obj,
    fun K n ↦ projectionComparison_evaluation A I K.obj n,
    completeExchange_comparison sq A I, fun K n ↦ towerExchange_evaluation sq A I K.obj n⟩

end CategoryTheory.AdicSites
