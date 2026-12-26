/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Finite.FinitePullbackTensorConstruction
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Derived.DerivedPullbackTensorHom
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Canonical.ProEtaleCanonicalTensorPullback
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleOperationsSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Completed.CompletedPullbackTowerCore
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Completed.CompletedPullbackTowerNaturality
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Completed.CompletedPullbackTowerTensorLevel
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Completed.CompletedPullbackTowerIsoExistence
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Supporting.Tensor.CoherentTensorRoosComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Supporting.NaturalCoherentTensorLevel
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SmoothPurity.UnitNormalizedCochainTensor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SixFunctors.SitePullbackTensorGenerators
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Integral.IntegralPullbackDescentComponents
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.TensorPullbackRepresentativeDescent
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
import all Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AlgebraicInverseImage
import all Mathlib.Algebra.Category.ModuleCat.Sheaf
import all Mathlib.Algebra.Category.Ring.Limits
import all Mathlib.Algebra.Category.Grp.Limits
import all Mathlib.CategoryTheory.Sites.Whiskering
import all Mathlib.CategoryTheory.Sites.Equivalence
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
import all Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import all Mathlib.Algebra.Category.Grp.FilteredColimits
import all Mathlib.Algebra.Homology.BifunctorShift
import all Mathlib.Algebra.Homology.QuasiIso
import all Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import all Mathlib.CategoryTheory.Limits.EssentiallySmall
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import all Mathlib.CategoryTheory.Limits.ExactFunctor
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
import all Mathlib.Algebra.Homology.HomologicalComplex
import all Mathlib.Algebra.Homology.Additive
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.RingedToposFlatPullback
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AlgebraicInverseImageOfUniverses
import all Mathlib.CategoryTheory.Types.Basic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatAlgebraicInverseImageOfUniverses
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatEquationalCriterionOfUniverses
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatLocalRelationsOfUniverses
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.WeakSheafifyAddCommGrpLeftExact
import all Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import all Mathlib.LinearAlgebra.TensorProduct.Vanishing
import all Mathlib.RingTheory.TensorProduct.DirectLimitFG
import all Mathlib.LinearAlgebra.TensorProduct.Finiteness
import all Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import all Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.InverseImageLocalFamilies
import all Mathlib.CategoryTheory.Sites.Sheaf
import all Mathlib.CategoryTheory.Sites.LocallyBijective
import all Mathlib.CategoryTheory.Sites.Limits
import all Mathlib.CategoryTheory.Adjunction.Limits
import all Mathlib.CategoryTheory.Limits.Types.Pullbacks
import all Mathlib.CategoryTheory.Functor.EpiMono
import all Mathlib.CategoryTheory.Limits.Types.Equalizers
import all Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import all Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.ScalarTensorComparisonOfUniverses
import all Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import all Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import all Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorMappingCone
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
import all Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import all Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedToposAdaptedFlatResolution
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedToposPullbackFilteredColimits
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import all Mathlib.CategoryTheory.Sites.PreservesSheafification
import all Mathlib.CategoryTheory.Limits.Preserves.Limits
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
import all Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import all Mathlib.RingTheory.Flat.CategoryTheory
import all Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import all Mathlib.Algebra.Homology.Embedding.CochainComplex
import all Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import all Mathlib.Algebra.Category.Grp.AB
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedToposAcyclicKFlatPullback
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients
import all Mathlib.CategoryTheory.Monoidal.Preadditive
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
import all Mathlib.CategoryTheory.Monoidal.Closed.Basic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Completed.CompletedTowerFinitePullbackKFlat
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedDerivedTensorHomAdjunction
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Ringed.RingedDerivedTensorNativeSupplement
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KInjectiveHomComplexOfUniverses
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplex
import all Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomTensorDegreewiseIso
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.CochainTensoratorExistence
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainTensorUniverses
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Site.SiteTensorFunctorialitySupplement
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.Monoidal
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainInverseComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdjunctionRingOperations
import all Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import all Mathlib.CategoryTheory.Adjunction.Basic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GeometricModuleConstruction
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedToposRingData
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Ringed.RingedToposMorphismSupplement
import all Mathlib.CategoryTheory.Sites.CartesianMonoidal
import all Mathlib.CategoryTheory.Monoidal.CommGrp_
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Monoidal.Mod
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GeometricModuleTransport
import all Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.InternalHom
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplexComponents
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.Instances.CochainComplex
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomotopyCategory.InternalHom
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.ModuleTensorGenerators
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.CochainCoefficientArrowsSupplement

/-! # Coherent reduction and strict tower realizations

This file fixes the coherent reduction/limit presentations of the integral pullback and tensor
realizations, normalized by their strict Roos models, and the pullback/tensor comparison of
coherent derived systems.

## Main definitions

* `pullbackTensorOrdinaryReduction` and its adjunction fix coherent reduction.
* `pullbackTensorLimitRoos` fixes the total-limit/Roos normalization.

## Implementation details

The full strict tensor-model normalization is kept behind the named predicate
`pullbackTensorIntegralTensorNormalization`, so that selecting its unique isomorphism does not
repeatedly type-check the full square.

## References

* Stacks Project, Lemma 21.18.4 (Tag 07A4), together with Tags 03EL, 06YU, 06YY, 08TC,
  0941 and 099N.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option synthInstance.maxSize 2048
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [-instance] WeilConjectures.integralOperationsSiteSmall

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures
open WeilConjectures.GeneralAlgebraicallyClosedCoefficients

namespace WeilConjectures

-- Residue fields only occur in hypotheses; avoid unfolding them during instance search.
attribute [local irreducible] Scheme.residueField
  HasDerivedCategory.standard CategoryTheory.Functor.leftAdjoint
  CategoryTheory.Functor.mapDerivedCategory

section CoherentSystems

open CategoryTheory.Limits CategoryTheory.Functor Opposite

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

attribute [local irreducible] pullbackTensorTensorTowerLevel in
theorem pullbackTensorTensorTower_existsUnique (W : Scheme.{u})
    (P Q : CochainComplex (integralTowerModules l E W) ℤ) :
    ∃! e : pullbackTensorRestrictedTower l E W
      ((coefficientTotalTensor.{u, u + 1, u}
        (coefficientSequenceTopology (ProEt.topology W))
        (coefficientSequenceCommRingSheaf l E W)).obj
        ((((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ)).obj P),
          (((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ)).obj Q))) ≅
      (integralOperationsTensorTowerFunctor l E W).obj (P,Q),
      ∀ n : ℕ, e.app (op n) = pullbackTensorTensorTowerLevel l E W P Q n := by
  obtain ⟨e, he⟩ := pullbackTensorTensorTower_exists l E W P Q
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply Iso.ext
  apply NatTrans.ext
  funext n
  obtain ⟨n⟩ := n
  have he'h := congrArg Iso.hom (he' n)
  have heh := congrArg Iso.hom (he n)
  change (e'.app (op n)).hom = (e.app (op n)).hom
  exact he'h.trans heh.symm

/-- The uniquely prescribed strict tensor tower comparison. -/
def pullbackTensorTensorTower (W : Scheme.{u})
    (P Q : CochainComplex (integralTowerModules l E W) ℤ) :=
  pullbackTensorUniqueChoice (pullbackTensorTensorTower_existsUnique l E W P Q)

private theorem pullbackTensorTensorTower_app (W : Scheme.{u})
    (P Q : CochainComplex (integralTowerModules l E W) ℤ) (n : ℕ) :
    (pullbackTensorTensorTower l E W P Q).app (op n) =
      pullbackTensorTensorTowerLevel l E W P Q n :=
  (pullbackTensorTensorTower_existsUnique l E W P Q).exists.choose_spec n

private theorem pullbackTensorTensorLevelComparison_app (W : Scheme.{u})
    (P Q : CochainComplex (integralTowerModules l E W) ℤ) (n : ℕ) :
    (pullbackTensorTensorLevelComparison l E W n).app (P,Q) =
      pullbackTensorTensorTowerLevel l E W P Q n := by
  apply Iso.ext
  rfl

attribute [local irreducible] coefficientSequenceRestriction scalarReductionExtension
  completedIntegralCommRingSheafUnrestricted coefficientTotalTensor
  pullbackTensorTensorLevelComparison pullbackTensorTensorTower pullbackTensorTensorTowerLevel
  integralOperationsTensorLevel in
private theorem pullbackTensorTensorTower_naturality (W : Scheme.{u})
    {P Q : CochainComplex (integralTowerModules l E W) ℤ ×
      CochainComplex (integralTowerModules l E W) ℤ} (g : P ⟶ Q) :
    HomologicalComplex.complexOfFunctorsToFunctorToComplex.map
        (((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).map
          ((coefficientTotalTensor.{u, u + 1, u}
            (coefficientSequenceTopology (ProEt.topology W))
            (coefficientSequenceCommRingSheaf l E W)).map
            ((((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ)).prod
              ((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ))).map g))) ≫
      (pullbackTensorTensorTower l E W Q.1 Q.2).hom =
    (pullbackTensorTensorTower l E W P.1 P.2).hom ≫
      (integralOperationsTensorTowerFunctor l E W).map g := by
  apply pullbackTensorTowerNaturality_from_levelComparison l E W
    (fun P Q ↦ pullbackTensorTensorTower l E W P Q) ?_ g
  intro P Q n
  exact (pullbackTensorTensorTower_app l E W P Q n).trans
    (pullbackTensorTensorLevelComparison_app l E W P Q n).symm

/-- The total limit of a coherent complex, normalized by the actual Roos model. -/
def pullbackTensorLimitRoos (W : Scheme.{u})
    (C : CochainComplex (coefficientSequenceModules l E W) ℤ) :
    (coefficientSequenceLimit l E W).obj (DerivedCategory.Q.obj C) ≅
      DerivedCategory.Q.obj (integralOperationsRoos (pullbackTensorRestrictedTower l E W C)) :=
  (coefficientConstantTowerLimit l E W).mapIso
    ((coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.app C) ≪≫
  (pullbackTensorRoosModel l E W).app
    (((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).obj C)

/-- Pullback in the coherent reduction/limit presentation, before restricting objects. -/
def pullbackTensorReferencePullback {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  (pullbackTensorCalculus l E Y).reduction ⋙ pullbackTensorSequenceDerived l E f ⋙
    coefficientSequenceLimit l E X

/-- Completed tensor in the coherent reduction/limit presentation. -/
def pullbackTensorReferenceTensor (W : Scheme.{u}) :=
  ((pullbackTensorCalculus l E W).reduction.prod
    (pullbackTensorCalculus l E W).reduction) ⋙
      (pullbackTensorCalculus l E W).systemClosed.tensor ⋙ coefficientSequenceLimit l E W

/-- The coherent pullback presentation computes the actual strict finite-pullback Roos model. -/
def pullbackTensorReferencePullbackModel {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : (integralOperationsGoodComplex l E Y).FullSubcategory) :
    (pullbackTensorReferencePullback l E f).obj (DerivedCategory.Q.obj P.obj) ≅
      (integralOperationsPullbackOnGood l E f).obj P :=
  (coefficientSequenceLimit l E X).mapIso
    ((pullbackTensorSequenceDerived l E f).mapIso
      ((pullbackTensorReductionModel l E Y).app P)) ≪≫
  (coefficientSequenceLimit l E X).mapIso
    ((pullbackTensorSequenceInverse l E f).mapDerivedCategoryFactors.app
      (((pullbackTensorOrdinaryReduction l E Y).mapHomologicalComplex (.up ℤ)).obj P.obj)) ≪≫
  pullbackTensorLimitRoos l E X _ ≪≫
  DerivedCategory.Q.mapIso
    (integralOperationsRoosFunctor.mapIso (pullbackTensorPullbackTower l E f P.obj))

attribute [local irreducible] coefficientSequenceRestriction scalarReductionExtension
  completedIntegralCommRingSheafUnrestricted in
private def pullbackTensorReferencePullbackModelIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    integralOperationsGoodLocalization l E Y ⋙ pullbackTensorReferencePullback l E f ≅
      integralOperationsPullbackOnGood l E f := by
  let R := (pullbackTensorOrdinaryReduction l E Y).mapHomologicalComplex (.up ℤ)
  let I := (pullbackTensorSequenceInverse l E f).mapHomologicalComplex (.up ℤ)
  let S := (coefficientSequenceRestriction l E X).mapHomologicalComplex (.up ℤ)
  let T := HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (T := ℕᵒᵖ) (V := integralTowerModules l E X) (c := .up ℤ)
  let t : R ⋙ I ⋙ S ⋙ T ≅ integralOperationsPullbackTowerFunctor l E f :=
    NatIso.ofComponents (fun C ↦ pullbackTensorPullbackTower l E f C) (by
      intro C D g
      exact pullbackTensorPullbackTower_naturality l E f g)
  let r := Functor.isoWhiskerRight
      (coefficientSequenceRestriction l E X).mapDerivedCategoryFactors
      (coefficientConstantTowerLimit l E X) ≪≫
    Functor.isoWhiskerLeft S (pullbackTensorRoosModel l E X)
  let a := Functor.isoWhiskerRight
    (Functor.isoWhiskerRight (pullbackTensorReductionModel l E Y)
      (pullbackTensorSequenceDerived l E f)) (coefficientSequenceLimit l E X)
  let b := Functor.isoWhiskerLeft (integralOperationsGoodComplex l E Y).ι
    (Functor.isoWhiskerLeft R
      (Functor.isoWhiskerRight (pullbackTensorSequenceInverse l E f).mapDerivedCategoryFactors
        (coefficientSequenceLimit l E X)))
  let c := Functor.isoWhiskerLeft ((integralOperationsGoodComplex l E Y).ι ⋙ R ⋙ I) r
  let d := Functor.isoWhiskerLeft (integralOperationsGoodComplex l E Y).ι
    (Functor.isoWhiskerRight (Functor.isoWhiskerRight t integralOperationsRoosFunctor)
      DerivedCategory.Q)
  exact a ≪≫ b ≪≫ c ≪≫ d

private theorem pullbackTensorReferencePullbackModelIso_app {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : (integralOperationsGoodComplex l E Y).FullSubcategory) :
    (pullbackTensorReferencePullbackModelIso l E f).app P =
      pullbackTensorReferencePullbackModel l E f P := by
  apply Iso.ext
  rfl

attribute [local irreducible] integralPullbackDescent pullbackTensorReferencePullbackModel in
attribute [local implicit_reducible] integralDerivedPullback integralDerivedPullbackComparison
  integralOperationsGoodLocalization in
/-- The actual integral pullback is identified with coherent reduction and limit
by equality with its full strict Roos comparison on every good representative. -/
theorem pullbackTensorIntegralPullbackModel_existsUnique {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∃! e : integralDerivedPullback l E f ≅ pullbackTensorReferencePullback l E f,
      ∀ P : (integralOperationsGoodComplex l E Y).FullSubcategory,
        e.app (DerivedCategory.Q.obj P.obj) =
          (integralDerivedPullbackComparison l E f).app P ≪≫
            (pullbackTensorReferencePullbackModel l E f P).symm := by
  obtain ⟨e, he, hu⟩ := normalizedDescentComponents_existsUnique
    (integralOperationsGoodLocalization l E Y) (integralPullbackDescent l E f).functor
    (integralOperationsPullbackOnGood l E f) (integralPullbackDescent l E f).comparison
    (integralPullbackDescent l E f).universal (pullbackTensorReferencePullback l E f)
    (pullbackTensorReferencePullbackModelIso l E f)
  refine ⟨e, ?_, ?_⟩
  · intro P
    rw [← pullbackTensorReferencePullbackModelIso_app l E f P]
    exact he P
  · intro e' h'
    apply hu e'
    intro P
    rw [pullbackTensorReferencePullbackModelIso_app]
    exact h' P

/-- The uniquely Roos-normalized integral pullback realization. -/
def pullbackTensorIntegralPullbackModel {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  pullbackTensorUniqueChoice (pullbackTensorIntegralPullbackModel_existsUnique l E f)

/-- Ordinary coherent reduction preserves K-flat representatives. -/
theorem pullbackTensorReductionGood (W : Scheme.{u})
    (P : (integralOperationsGoodComplex l E W).FullSubcategory) :
    @CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (ℕ × W.ProEt) (inferInstance : Category.{u} (ℕ × W.ProEt))
      (pullbackTensorSequenceSmall W)
      (coefficientSequenceTopology (ProEt.topology W))
      (coefficientSequenceCommRingSheaf l E W)
      (((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ)).obj P.obj) := by
  apply pullbackTensorSequenceKFlat_of_evaluations l E W
  intro n
  exact SheafOfModules.kFlat_iso_independent (integralCoefficientCommRingSheaf l E W n)
    ((pullbackTensorReductionEvaluationComplex l E W n).app P.obj)
    ((coefficientTensorModelPreservation l E W).1 P.obj P.property.1 n)

/-- The recorded system tensor model, at the actual sequence-site universes. -/
def pullbackTensorSystemModel (W : Scheme.{u})
    (P Q : CochainComplex (coefficientSequenceModules l E W) ℤ)
    (hP : @CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (ℕ × W.ProEt) (inferInstance : Category.{u} (ℕ × W.ProEt))
      (pullbackTensorSequenceSmall W) (coefficientSequenceTopology (ProEt.topology W))
      (coefficientSequenceCommRingSheaf l E W) P)
    (hQ : @CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (ℕ × W.ProEt) (inferInstance : Category.{u} (ℕ × W.ProEt))
      (pullbackTensorSequenceSmall W) (coefficientSequenceTopology (ProEt.topology W))
      (coefficientSequenceCommRingSheaf l E W) Q) :=
  CoefficientTensorModels.iso.{u, u + 1, u}
    (coefficientSequenceTopology (ProEt.topology W))
    (coefficientSequenceCommRingSheaf l E W) (pullbackTensorCalculus l E W).systemClosed
    (pullbackTensorCalculus l E W).systemTensorModel P Q hP hQ

/-- The reference tensor computes the prescribed full strict tensor tower. -/
def pullbackTensorReferenceTensorModel (W : Scheme.{u})
    (P Q : (integralOperationsGoodComplex l E W).FullSubcategory) :
    (pullbackTensorReferenceTensor l E W).obj
      (DerivedCategory.Q.obj P.obj, DerivedCategory.Q.obj Q.obj) ≅
      (integralOperationsTensorOnGood l E W).obj (P,Q) :=
  (coefficientSequenceLimit l E W).mapIso
    ((pullbackTensorCalculus l E W).systemClosed.tensor.mapIso
      (Iso.prod ((pullbackTensorReductionModel l E W).app P)
        ((pullbackTensorReductionModel l E W).app Q))) ≪≫
  (coefficientSequenceLimit l E W).mapIso
    (pullbackTensorSystemModel l E W _ _
      (pullbackTensorReductionGood l E W P) (pullbackTensorReductionGood l E W Q)).symm ≪≫
  pullbackTensorLimitRoos l E W _ ≪≫
  DerivedCategory.Q.mapIso
    (integralOperationsRoosFunctor.mapIso (pullbackTensorTensorTower l E W P.obj Q.obj))

attribute [local irreducible] coefficientSequenceRestriction scalarReductionExtension
  completedIntegralCommRingSheafUnrestricted coefficientTotalTensor pullbackTensorCalculus in
private def pullbackTensorTensorTowerComparison (W : Scheme.{u}) :
    (((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ)).prod
      ((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ))) ⋙
      (coefficientTotalTensor.{u, u + 1, u} (coefficientSequenceTopology (ProEt.topology W))
      (coefficientSequenceCommRingSheaf l E W)) ⋙ ((coefficientSequenceRestriction l E
      W).mapHomologicalComplex (.up ℤ)) ⋙ (HomologicalComplex.complexOfFunctorsToFunctorToComplex (T
      := ℕᵒᵖ) (V := integralTowerModules l E W) (c := .up ℤ)) ≅ integralOperationsTensorTowerFunctor
      l E W :=
  NatIso.ofComponents (fun C ↦ pullbackTensorTensorTower l E W C.1 C.2) (by
      intro C D g
      exact pullbackTensorTensorTower_naturality l E W g)

private def pullbackTensorReferenceTensorModelIso (W : Scheme.{u}) :
    ((integralOperationsGoodLocalization l E W).prod
      (integralOperationsGoodLocalization l E W)) ⋙ pullbackTensorReferenceTensor l E W ≅
        integralOperationsTensorOnGood l E W :=
  pullbackTensorCoherentTensorRoosComparison l E W
    (fun P ↦ pullbackTensorReductionGood l E W P) (pullbackTensorTensorTowerComparison l E W)

attribute [local irreducible] coefficientSequenceRestriction scalarReductionExtension
  completedIntegralCommRingSheafUnrestricted coefficientTotalTensor pullbackTensorCalculus in
private theorem pullbackTensorReferenceTensorModelIso_app (W : Scheme.{u})
    (P Q : (integralOperationsGoodComplex l E W).FullSubcategory) :
    (pullbackTensorReferenceTensorModelIso l E W).app (P,Q) =
      pullbackTensorReferenceTensorModel l E W P Q := by
  change (pullbackTensorCoherentTensorRoosComparison l E W
    (fun P ↦ pullbackTensorReductionGood l E W P)
    (pullbackTensorTensorTowerComparison l E W)).app (P,Q) = _
  rw [pullbackTensorCoherentTensorRoosComparison_app]
  rfl

/-- The full strict tensor-model normalization, stated as a named predicate. -/
def pullbackTensorIntegralTensorNormalization (W : Scheme.{u})
    (e : integralCompletedTensor l E W ≅ pullbackTensorReferenceTensor l E W) : Prop :=
  ∀ P Q : (integralOperationsGoodComplex l E W).FullSubcategory,
        e.app (DerivedCategory.Q.obj P.obj, DerivedCategory.Q.obj Q.obj) =
          (integralCompletedTensorComparison l E W).app (P,Q) ≪≫
            (pullbackTensorReferenceTensorModel l E W P Q).symm

attribute [local irreducible] pullbackTensorIntegralTensorNormalization

attribute [local irreducible] integralCompletedTensorDescent
  pullbackTensorReferenceTensorModel in
attribute [local implicit_reducible] integralCompletedTensor integralCompletedTensorComparison
  integralOperationsGoodLocalization in
/-- The integral tensor realization is fixed by its complete strict Roos model. -/
theorem pullbackTensorIntegralTensorModel_existsUnique (W : Scheme.{u}) :
    ∃! e : integralCompletedTensor l E W ≅ pullbackTensorReferenceTensor l E W,
      pullbackTensorIntegralTensorNormalization l E W e := by
  obtain ⟨e, he, hu⟩ := normalizedDescentComponents_existsUnique
    ((integralOperationsGoodLocalization l E W).prod (integralOperationsGoodLocalization l E W))
    (integralCompletedTensorDescent l E W).functor (integralOperationsTensorOnGood l E W)
    (integralCompletedTensorDescent l E W).comparison
    (integralCompletedTensorDescent l E W).universal (pullbackTensorReferenceTensor l E W)
    (pullbackTensorReferenceTensorModelIso l E W)
  refine ⟨e, ?_, ?_⟩
  · unfold pullbackTensorIntegralTensorNormalization
    intro P Q
    rw [← pullbackTensorReferenceTensorModelIso_app l E W P Q]
    exact he (P,Q)
  · intro e' h'
    unfold pullbackTensorIntegralTensorNormalization at h'
    apply hu e'
    rintro ⟨P,Q⟩
    rw [pullbackTensorReferenceTensorModelIso_app]
    exact h' P Q

/-- The uniquely Roos-normalized tensor realization. -/
def pullbackTensorIntegralTensorModel (W : Scheme.{u}) :=
  pullbackTensorUniqueChoice (pullbackTensorIntegralTensorModel_existsUnique l E W)

/-- The ordinary tensor comparison on coherent complexes is determined on every
pure-tensor total summand by the actual inverse-image adjunction unit. -/
theorem pullbackTensorSequenceCochain_existsUnique {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∃! e : coefficientTotalTensor.{u, u + 1, u}
        (coefficientSequenceTopology (ProEt.topology Y))
        (coefficientSequenceCommRingSheaf l E Y) ⋙
        (pullbackTensorSequenceInverse l E f).mapHomologicalComplex (.up ℤ) ≅
      (((pullbackTensorSequenceInverse l E f).mapHomologicalComplex (.up ℤ)).prod
        ((pullbackTensorSequenceInverse l E f).mapHomologicalComplex (.up ℤ))) ⋙
        coefficientTotalTensor.{u, u + 1, u}
          (coefficientSequenceTopology (ProEt.topology X))
          (coefficientSequenceCommRingSheaf l E X),
      ∀ (P Q : CochainComplex (coefficientSequenceModules l E Y) ℤ)
        (p q k : ℤ) (h : p + q = k) (V : ℕ × Y.ProEt)
        (x : (P.X p).val.obj (op V)) (y : (Q.X q).val.obj (op V)),
        ((e.hom.app (P,Q)).f k).val.app
          (op ((pullbackTensorSequenceBase f).obj V))
          (((pullbackTensorSequenceAdjunction l E f).unit.app
            (((coefficientTotalTensor.{u, u + 1, u}
              (coefficientSequenceTopology (ProEt.topology Y))
              (coefficientSequenceCommRingSheaf l E Y)).obj (P,Q)).X k)).val.app (op V)
            (coefficientTensorGenerator.{u, u + 1, u}
              (coefficientSequenceTopology (ProEt.topology Y))
              (coefficientSequenceCommRingSheaf l E Y) P Q p q k h (op V) x y)) =
        coefficientTensorGenerator.{u, u + 1, u}
          (coefficientSequenceTopology (ProEt.topology X))
          (coefficientSequenceCommRingSheaf l E X)
          (((pullbackTensorSequenceInverse l E f).mapHomologicalComplex (.up ℤ)).obj P)
          (((pullbackTensorSequenceInverse l E f).mapHomologicalComplex (.up ℤ)).obj Q)
          p q k h (op ((pullbackTensorSequenceBase f).obj V))
          (((pullbackTensorSequenceAdjunction l E f).unit.app (P.X p)).val.app (op V) x)
          (((pullbackTensorSequenceAdjunction l E f).unit.app (Q.X q)).val.app (op V) y) := by
  let : RepresentablyFlat (proEtaleBaseChange f) := flat_of_preservesFiniteLimits _
  let : RepresentablyFlat (pullbackTensorSequenceBase f) := by
    refine ⟨fun W ↦ ?_⟩
    exact IsCofiltered.of_equivalence
      (StructuredArrow.prodEquivalence W.1 W.2 (𝟭 ℕ) (proEtaleBaseChange f)).symm
  exact SemilinearSections.unitNormalizedCochainTensor.{u + 1, u, u}
    (coefficientSequenceTopology (ProEt.topology Y))
    (coefficientSequenceTopology (ProEt.topology X)) (pullbackTensorSequenceBase f)
    (coefficientSequenceCommRingSheaf l E Y) (coefficientSequenceCommRingSheaf l E X)
    (pullbackTensorSequenceRing l E f) (pullbackTensorSequenceInverse l E f)
    (pullbackTensorSequenceAdjunction l E f)
    (SemilinearSections.sitePullbackTensorGenerators
      (coefficientSequenceTopology (ProEt.topology Y))
      (coefficientSequenceTopology (ProEt.topology X)) (pullbackTensorSequenceBase f)
      (coefficientSequenceCommRingSheaf l E Y) (coefficientSequenceCommRingSheaf l E X)
      (pullbackTensorSequenceRing l E f) (pullbackTensorSequenceInverse l E f)
      (pullbackTensorSequenceAdjunction l E f)).exists.choose

/-- The pure-tensor normalized comparison of strict coherent complexes. -/
def pullbackTensorSequenceCochain {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  pullbackTensorUniqueChoice (pullbackTensorSequenceCochain_existsUnique l E f)

/-- Exact sequence inverse image preserves K-flatness. -/
theorem pullbackTensorSequenceGood {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : CochainComplex (coefficientSequenceModules l E Y) ℤ)
    (hP : @CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (ℕ × Y.ProEt) (inferInstance : Category.{u} (ℕ × Y.ProEt))
      (pullbackTensorSequenceSmall Y) (coefficientSequenceTopology (ProEt.topology Y))
      (coefficientSequenceCommRingSheaf l E Y) P) :
    @CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (ℕ × X.ProEt) (inferInstance : Category.{u} (ℕ × X.ProEt))
      (pullbackTensorSequenceSmall X) (coefficientSequenceTopology (ProEt.topology X))
      (coefficientSequenceCommRingSheaf l E X)
      (((pullbackTensorSequenceInverse l E f).mapHomologicalComplex (.up ℤ)).obj P) := by
  apply pullbackTensorSequenceKFlat_of_evaluations l E X
  intro n
  exact SheafOfModules.kFlat_iso_independent (integralCoefficientCommRingSheaf l E X n)
    ((pullbackTensorInverseEvaluationComplex l E f n).app P)
    (completedTowerFinitePullbackKFlat l E f n
      (((coefficientSequenceEvaluation l E Y n).mapHomologicalComplex (.up ℤ)).obj P)
      ((coefficientTensorModelPreservation l E Y).2 P hP n))

/-- The derived coherent comparison is uniquely fixed before applying Rlim. -/
theorem pullbackTensorSystemComparison_existsUnique {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∃! e : (pullbackTensorCalculus l E Y).systemClosed.tensor ⋙
        pullbackTensorSequenceDerived l E f ≅
      ((pullbackTensorSequenceDerived l E f).prod (pullbackTensorSequenceDerived l E f)) ⋙
        (pullbackTensorCalculus l E X).systemClosed.tensor,
      ∀ (P Q : CochainComplex (coefficientSequenceModules l E Y) ℤ)
        (hP : @CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
          (ℕ × Y.ProEt) (inferInstance : Category.{u} (ℕ × Y.ProEt))
          (pullbackTensorSequenceSmall Y) (coefficientSequenceTopology (ProEt.topology Y))
          (coefficientSequenceCommRingSheaf l E Y) P)
        (hQ : @CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
          (ℕ × Y.ProEt) (inferInstance : Category.{u} (ℕ × Y.ProEt))
          (pullbackTensorSequenceSmall Y) (coefficientSequenceTopology (ProEt.topology Y))
          (coefficientSequenceCommRingSheaf l E Y) Q),
        (pullbackTensorSequenceDerived l E f).map
          (pullbackTensorSystemModel l E Y P Q hP hQ).hom ≫
          e.hom.app (DerivedCategory.Q.obj P, DerivedCategory.Q.obj Q) ≫
          (pullbackTensorCalculus l E X).systemClosed.tensor.map
            (Prod.mkHom ((pullbackTensorSequenceInverse l E f).mapDerivedCategoryFactors.hom.app P)
              ((pullbackTensorSequenceInverse l E f).mapDerivedCategoryFactors.hom.app Q)) =
        (pullbackTensorSequenceInverse l E f).mapDerivedCategoryFactors.hom.app _ ≫
          DerivedCategory.Q.map ((pullbackTensorSequenceCochain l E f).hom.app (P,Q)) ≫
          (pullbackTensorSystemModel l E X _ _
            (pullbackTensorSequenceGood l E f P hP)
            (pullbackTensorSequenceGood l E f Q hQ)).hom := by
  let JY := coefficientSequenceTopology (ProEt.topology Y)
  let JX := coefficientSequenceTopology (ProEt.topology X)
  let AY := coefficientSequenceCommRingSheaf l E Y
  let AX := coefficientSequenceCommRingSheaf l E X
  let PY : ObjectProperty (CochainComplex (coefficientSequenceModules l E Y) ℤ) :=
    @CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (ℕ × Y.ProEt) _ (pullbackTensorSequenceSmall Y) JY AY
  let PX : ObjectProperty (CochainComplex (coefficientSequenceModules l E X) ℤ) :=
    @CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (ℕ × X.ProEt) _ (pullbackTensorSequenceSmall X) JX AX
  let V := (HomologicalComplex.quasiIso (coefficientSequenceModules l E Y) (.up ℤ)).inverseImage
    PY.ι
  let : (PY.ι ⋙ DerivedCategory.Q).IsLocalization V :=
    CategoryTheory.RingedDerivedNative.kFlatLocalization.{u + 1, u, u} JY AY
  let ff' := Localization.fullyFaithfulWhiskeringLeft
    ((PY.ι ⋙ DerivedCategory.Q).prod (PY.ι ⋙ DerivedCategory.Q)) (V.prod V)
    (DerivedCategory (coefficientSequenceModules l E X))
  exact tensorComparisonDescent DerivedCategory.Q DerivedCategory.Q
    ((pullbackTensorSequenceInverse l E f).mapHomologicalComplex (.up ℤ))
    (pullbackTensorSequenceDerived l E f)
    (pullbackTensorSequenceInverse l E f).mapDerivedCategoryFactors.hom PY PX
    (fun P hP ↦ pullbackTensorSequenceGood l E f P hP) ff'
    (coefficientTotalTensor.{u, u + 1, u} JY AY)
    (coefficientTotalTensor.{u, u + 1, u} JX AX)
    (pullbackTensorCalculus l E Y).systemClosed.tensor
    (pullbackTensorCalculus l E X).systemClosed.tensor
    (pullbackTensorCalculus l E Y).systemTensorModel.comparison
    (pullbackTensorCalculus l E X).systemTensorModel.comparison
    (pullbackTensorSequenceCochain l E f)
    (fun P _ ↦ ((pullbackTensorSequenceInverse l E f).mapDerivedCategoryFactors.app P).isIso_hom)
    (fun P Q _ _ ↦ ((pullbackTensorSequenceInverse l E f).mapDerivedCategoryFactors.app
      ((coefficientTotalTensor.{u, u + 1, u} JY AY).obj (P,Q))).isIso_hom)

/-- The canonical comparison as a map of coherent derived systems. -/
def pullbackTensorSystemComparison {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  pullbackTensorUniqueChoice (pullbackTensorSystemComparison_existsUnique l E f)

end CoherentSystems

end WeilConjectures
