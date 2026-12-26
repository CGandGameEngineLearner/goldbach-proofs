/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Pbc.PbcActualStrictPullback
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.WeilSheaf.Ordinary.OrdinaryIntegralPullbackConstruction
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Integral.IntegralStratifiedPerfectCharacterization
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleCountableProductsExact
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleDerivedCategory
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Completed.CompletedIntegralCoefficientsSupplement
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleAffineWeaklyContractibleCover
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleAffineContractibleExtension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.WeaklyContractible
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleWeaklyContractibleEvaluationColimitsSupplement
import Mathlib.CategoryTheory.Sites.CompatibleSheafification
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Abelian
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-! # Normalized data for ordinary integral inputs

Predicates and structures describing the data attached to an edge `h : U ⟶ T` for integral
`l`-adic coefficients: the coefficient and adjunction conditions, the normalized
tensor/pullback identification, and the matching of the completed pullback with the strict
reduction tower and its Roos coordinates.

## Implementation details

Coefficients, operations, completeness and constructibility are the published constructions.
The pullback identification is normalized by tensor-unit sections and the universal derived
counits. The completion identification is pinned by the strict tower and its Roos coordinates.

## References

- Bhatt--Scholze, *The pro-étale topology for schemes*, Definition 6.5.1, Lemma 6.5.9,
  Proposition 4.2.8, Proposition 6.6.11, Remark 6.8.15
- Stacks Project, Tags 03D3, 04JC, 06YY, 0941, 099N
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme

namespace WeilConjectures

/-- Coefficient, exactness, inverse-image and adjunction conditions for one edge.
The inverse-image identification sends a section to its tensor with 1. -/
def PbcProperIntegralEdgeInputs {A : Type (u + 1)} [CommRing A]
    (d : AdicCoefficientDatum A) {U T : Scheme.{u}} (h : U ⟶ T) : Prop :=
  IsIso (completedCoefficientMap h d) ∧
  (∀ n : ℕ,
    completedCoefficientMap h d ≫ pbcAdicProjection U d n =
      (proEtaleSheafInverseImage h CommRingCat.{u + 1}).map (pbcAdicProjection T d n) ≫
        completedFiniteCoefficientMap h d n) ∧
  (∀ (a b : ℕᵒᵖ) (v : a ⟶ b),
    completedFiniteCoefficientMap h d a.unop ≫ (pbcAdicRings U d).map v =
      (proEtaleSheafInverseImage h CommRingCat.{u + 1}).map
        ((pbcAdicRings T d).map v) ≫ completedFiniteCoefficientMap h d b.unop) ∧
  PreservesFiniteLimits (completedModulePullback h d) ∧
  PreservesFiniteColimits (completedModulePullback h d) ∧
  Nonempty (completedModulePullback h d ⊣ completedModuleDirectImage h d) ∧
  ∃! e : proEtaleModuleInverseImage h (pbcAdicCompletion T d) ≅
      completedModulePullback h d ⋙ pbcRestrict (completedCoefficientMap h d),
    ∀ (M : pbcModules T (pbcAdicCompletion T d)) (V : U.ProEtᵒᵖ)
      (x : ((proEtaleModuleInverseImage h (pbcAdicCompletion T d)).obj M).val.obj V),
      (e.hom.app M).val.app V x =
        reductionTensorSection U (completedCoefficientMap h d)
          ((proEtaleModuleInverseImage h (pbcAdicCompletion T d)).obj M) V 1 x

/-- The canonical localization factorization for the published coefficient transport. -/
def pbcIntegralDetailedTransportFactors (T : Scheme.{u}) (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] :=
  letI := (integralDetailedCoefficientRestriction_exact T l E).1
  letI := (integralDetailedCoefficientRestriction_exact T l E).2
  (SheafOfModules.restrictScalars.{u + 1}
    (integralDetailedCoefficientComparison T l E).hom).mapDerivedCategoryFactors

/-- The normalized ordinary tensor/pullback identification between the two published
coefficient presentations. Module components preserve the actual adjunction-unit sections;
derived components preserve the universal counits on every flat-term K-flat complex.
These conditions fix the identification, rather than merely comparing its endpoints. -/
structure PbcProperIntegralPullbackIdentification (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    {U T : Scheme.{u}} (h : U ⟶ T) where
  /-- Tensor/pullback comparison with the quotient-normalized scalar restrictions. -/
  moduleIso : ordinaryIntegralModulePull l E h ⋙
      SheafOfModules.restrictScalars.{u + 1}
        (integralDetailedCoefficientComparison U l E).hom ≅
    SheafOfModules.restrictScalars.{u + 1}
        (integralDetailedCoefficientComparison T l E).hom ⋙
      completedModulePullback h (pbcIntegralDatum l E)
  /-- The comparison takes the actual tensor-unit generator to the actual generator. -/
  module_unit : ∀ (M : integralTowerModules l E T) (V : T.ProEt)
      (x : M.val.obj (op V)),
    (moduleIso.hom.app M).val.app (op ((proEtaleBaseChange h).obj V))
      (((ordinaryIntegralModuleAdjunction l E h).unit.app M).val.app (op V) x) =
    ((pbcActualModuleAdjunction h (pbcIntegralDatum l E)).unit.app
      ((SheafOfModules.restrictScalars.{u + 1}
        (integralDetailedCoefficientComparison T l E).hom).obj M)).val.app (op V) x
  /-- Ordinary derived pullback, before any completion. -/
  derivedIso : ordinaryIntegralDerivedPull l E h ⋙ integralDetailedTransport U l E ≅
    integralDetailedTransport T l E ⋙ completedOrdinaryPullback h (pbcIntegralDatum l E)
  /-- The derived identification is induced by moduleIso, with its actual counits. -/
  derived_counit : ∀ P : (integralOperationsGoodComplex l E T).FullSubcategory,
    derivedIso.hom.app (DerivedCategory.Q.obj P.obj) ≫
      (completedOrdinaryPullback h (pbcIntegralDatum l E)).map
        ((pbcIntegralDetailedTransportFactors T l E).hom.app
            P.obj) ≫
      completedOrdinaryPullbackComplexCounit h (pbcIntegralDatum l E)
        (((SheafOfModules.restrictScalars.{u + 1}
          (integralDetailedCoefficientComparison T l E).hom).mapHomologicalComplex (.up ℤ)).obj
            P.obj) =
    (integralDetailedTransport U l E).map (ordinaryIntegralPullComplexCounit l E h P.obj) ≫
      (pbcIntegralDetailedTransportFactors U l E).hom.app
          ((ordinaryIntegralPullComplex l E h).obj P.obj) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex moduleIso.hom (.up ℤ)).app P.obj)

/-- Scalar restriction on modules along the quotient-normalized coefficient comparison. -/
abbrev pbcIntegralTransportModules (T : Scheme.{u}) (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] :=
  SheafOfModules.restrictScalars.{u + 1} (integralDetailedCoefficientComparison T l E).hom

/-- Termwise restriction of cochain complexes along the same coefficient comparison. -/
abbrev pbcIntegralTransportComplex (T : Scheme.{u}) (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] :=
  (pbcIntegralTransportModules T l E).mapHomologicalComplex (.up ℤ)

/-- The actual pulled-back strict reduction tower of a transported representative. -/
def pbcIntegralActualTower (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    {U T : Scheme.{u}} (h : U ⟶ T)
    (P : CochainComplex (integralTowerModules l E T) ℤ) :=
  ((completedTowerModulePullback h (pbcIntegralDatum l E)).mapHomologicalComplex (.up ℤ)).obj
    ((completedReductionComplexTowerFunctor T (pbcIntegralDatum l E)).obj
      ((pbcIntegralTransportComplex T l E).obj P))

/-- The actual computation map from derived pulled-back reductions to that strict tower.
It uses only the coefficient-localization factor and the two universal derived counits. -/
def pbcIntegralActualTowerCounit (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    {U T : Scheme.{u}} (h : U ⟶ T)
    (P : CochainComplex (integralTowerModules l E T) ℤ) :
    (completedTowerPullback h (pbcIntegralDatum l E)).obj
        ((completedReductionTower T (pbcIntegralDatum l E)).obj
          ((integralDetailedTransport T l E).obj (DerivedCategory.Q.obj P))) ⟶
      DerivedCategory.Q.obj (pbcIntegralActualTower l E h P) :=
  (completedTowerPullback h (pbcIntegralDatum l E)).map
    ((completedReductionTower T (pbcIntegralDatum l E)).map
        ((pbcIntegralDetailedTransportFactors T l E).hom.app P) ≫
      completedReductionTowerComplexCounit T (pbcIntegralDatum l E)
        ((pbcIntegralTransportComplex T l E).obj P)) ≫
    completedTowerPullbackComplexCounit h (pbcIntegralDatum l E)
      ((completedReductionComplexTowerFunctor T (pbcIntegralDatum l E)).obj
        ((pbcIntegralTransportComplex T l E).obj P))

attribute [local irreducible] pbcIntegralActualTowerCounit

/-- Actual quotient augmentation after ordinary ambient module pullback. -/
def pbcIntegralActualTowerAugmentation (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    {U T : Scheme.{u}} (h : U ⟶ T)
    (P : CochainComplex (integralTowerModules l E T) ℤ) (n : ℕ) :=
  letI := completedReductionModuleTowerFunctor_additive T (pbcIntegralDatum l E)
  ((completedModulePullback h (pbcIntegralDatum l E)).mapHomologicalComplex (.up ℤ)).map
    ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map
      ((NatTrans.mapHomologicalComplex (completedReductionModuleUnit (pbcIntegralDatum l E) T)
        (.up ℤ)).app ((pbcIntegralTransportComplex T l E).obj P))).app (op n))

attribute [local irreducible] pbcIntegralActualTowerAugmentation

/-- Countable products in the actual completed coefficient module category. -/
instance pbcIntegralActualProducts (T : Scheme.{u}) (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] :
    HasCountableProducts (pbcModules T (pbcAdicCompletion T (pbcIntegralDatum l E))) :=
  (ProEt.countableProducts_exact.{u, u, 0} T
    (pbcAdicCompletion T (pbcIntegralDatum l E))).1

/-- Both cone coordinates of coefficient transport, with the given strict tower map. -/
def PbcIntegralRoosTransportCoordinates (U : Scheme.{u}) (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (C : ℕᵒᵖ ⥤ CochainComplex
      (pbcModules U (pbcAdicCompletion U (pbcIntegralDatum l E))) ℤ)
    (D : ℕᵒᵖ ⥤ CochainComplex (integralTowerModules l E U) ℤ)
    (t : C ≅ D ⋙ pbcIntegralTransportComplex U l E)
    (z : (pbcIntegralTransportComplex U l E).obj (integralOperationsRoos D) ≅
      integralOperationsRoos C) : Prop :=
  (∀ (n : ℕ) (i : ℤ),
        z.hom.f i ≫ (CochainComplex.mappingCocone.fst
            (towerTransitionEndomorphism (K := fun n : ℕ ↦ C.obj (op n))
              (integralOperationsTowerStep C))).f i ≫
          (Pi.π (fun m : ℕ ↦
            C.obj (op m)) n).f i =
        ((pbcIntegralTransportModules U l E).map
          ((CochainComplex.mappingCocone.fst
            (towerTransitionEndomorphism (K := fun n : ℕ ↦ D.obj (op n))
              (integralOperationsTowerStep D))).f i ≫
            (Pi.π (fun m : ℕ ↦
              D.obj (op m)) n).f i)) ≫
          (t.inv.app (op n)).f i) ∧
  (∀ (n : ℕ) (i j : ℤ) (hij : i + -1 = j),
        z.hom.f i ≫ (CochainComplex.mappingCocone.snd
            (towerTransitionEndomorphism (K := fun n : ℕ ↦ C.obj (op n))
              (integralOperationsTowerStep C))).v i j hij ≫
          (Pi.π (fun m : ℕ ↦
            C.obj (op m)) n).f j =
        ((pbcIntegralTransportModules U l E).map
          ((CochainComplex.mappingCocone.snd
            (towerTransitionEndomorphism (K := fun n : ℕ ↦ D.obj (op n))
              (integralOperationsTowerStep D))).v i j hij ≫
            (Pi.π (fun m : ℕ ↦
              D.obj (op m)) n).f j)) ≫
          (t.inv.app (op n)).f j)

attribute [local irreducible] PbcIntegralRoosTransportCoordinates

/-- The model comparison condition on `b`: the strict tower isomorphism preserves quotient-unit
generators, both coordinates pin transport of the Roos cone, and on every good representative
and every K-injective resolution `r` of the tower, `b` is the composite of `Cone(r)` with the
inclusion `ι` and the universal `Rlim` computation. -/
def PbcProperIntegralModelMatching (l : ℕ) [Fact l.Prime]
    (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    {U T : Scheme.{u}} (h : U ⟶ T)
    (a : PbcProperIntegralPullbackIdentification l E h)
    (b : integralDerivedPullback l E h ⋙ integralDetailedTransport U l E ≅
      integralDetailedTransport T l E ⋙ completedReductionTower T (pbcIntegralDatum l E) ⋙
        completedTowerPullback h (pbcIntegralDatum l E) ⋙
          completedTowerRlim (pbcIntegralDatum l E) U) : Prop :=
  ∀ P : (integralOperationsGoodComplex l E T).FullSubcategory,
    IsIso (pbcIntegralActualTowerCounit l E h P.obj) ∧
    ∃ (t : (pbcIntegralActualTower l E h P.obj).asFunctor ≅
        (integralOperationsPullbackTowerFunctor l E h).obj P.obj ⋙
          pbcIntegralTransportComplex U l E)
      (z : (pbcIntegralTransportComplex U l E).obj
          ((integralOperationsPullbackComplexFunctor l E h).obj P.obj) ≅
        integralOperationsRoos ((pbcIntegralActualTower l E h P.obj).asFunctor)),
      (∀ n : ℕ,
        (NatTrans.mapHomologicalComplex a.moduleIso.hom (.up ℤ)).app P.obj ≫
            pbcIntegralActualTowerAugmentation l E h P.obj n ≫ t.hom.app (op n) =
          (pbcIntegralTransportComplex U l E).map
            (((ordinaryIntegralQuotientAugmentation l E h).app P.obj).app (op n))) ∧
      PbcIntegralRoosTransportCoordinates U l E
        (pbcIntegralActualTower l E h P.obj).asFunctor
        ((integralOperationsPullbackTowerFunctor l E h).obj P.obj) t z ∧
      ∀ (I : CochainComplex (pbcTowers U (pbcAdicCompletion U (pbcIntegralDatum l E))) ℤ)
        (r : pbcIntegralActualTower l E h P.obj ⟶ I) [QuasiIso r] [I.IsKInjective]
        (_hi : ∀ i : ℤ, Injective (I.X i)),
        ∃ ι : ((lim : pbcTowers U (pbcAdicCompletion U (pbcIntegralDatum l E)) ⥤
              pbcModules U (pbcAdicCompletion U (pbcIntegralDatum l E))).mapHomologicalComplex
                (.up ℤ)).obj I ⟶ integralOperationsRoos I.asFunctor,
          (∀ (n : ℕ) (i : ℤ),
            ι.f i ≫ (CochainComplex.mappingCocone.fst
                (towerTransitionEndomorphism (K := fun n : ℕ ↦ I.asFunctor.obj (op n))
                  (integralOperationsTowerStep I.asFunctor))).f i ≫
              (Pi.π (fun m : ℕ ↦ I.asFunctor.obj (op m)) n).f i =
            ((NatTrans.mapHomologicalComplex (lim.π (op n)) (.up ℤ)).app I).f i) ∧
          (∀ (i j : ℤ) (hij : i + -1 = j),
            ι.f i ≫ (CochainComplex.mappingCocone.snd
              (towerTransitionEndomorphism (K := fun n : ℕ ↦ I.asFunctor.obj (op n))
                  (integralOperationsTowerStep I.asFunctor))).v
                i j hij = 0) ∧
          b.hom.app (DerivedCategory.Q.obj P.obj) ≫
              (completedTowerRlim (pbcIntegralDatum l E) U).map
                (pbcIntegralActualTowerCounit l E h P.obj ≫ DerivedCategory.Q.map r) ≫
              (Functor.rightDerivedFunctorObjQIso
                (lim : pbcTowers U (pbcAdicCompletion U (pbcIntegralDatum l E)) ⥤
                  pbcModules U (pbcAdicCompletion U (pbcIntegralDatum l E))) I).hom ≫
              DerivedCategory.Q.map ι =
            (integralDetailedTransport U l E).map
                ((integralDerivedPullbackComparison l E h).hom.app P) ≫
              (pbcIntegralDetailedTransportFactors U l E).hom.app
                ((integralOperationsPullbackComplexFunctor l E h).obj P.obj) ≫
              DerivedCategory.Q.map z.hom ≫
              DerivedCategory.Q.map (integralOperationsRoosFunctor.map
                (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map r))

attribute [local irreducible] PbcProperIntegralModelMatching


end WeilConjectures
