/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.ScalarExtensionTower.ScalarExtensionTowerRealizationData
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.ScalarExtensionTower.ScalarPullbackQuotientFormula
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.ScalarExtensionTower.ScalarOrdinaryPresentationCoordinates
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.IntegralCoherence.IntegralGoodQuotientPresentation
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.Integral.IntegralComparisonSequenceSystems
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.Coherent.CoherentQuotientOrdinaryLift
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Coefficient.CoefficientExtensionFiniteAssociation
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.Integral.IntegralComparisonRealizationModels
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.CompletionUnit.CompletionUnitModels
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Scalar.ScalarDataExistence
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Scalar.ScalarEvaluationTransposeExistence
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.SequenceScalarConstruction.SystemScalarPackageExists
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.ScalarExtensionTower.OrdinaryScalarTowerProof
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.CompletionUnit.CompletionUnitOrdinaryAdjunction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.Ordinary.OrdinaryQuotientPullbackTowerComparison

/-! # Fixed cochain coordinates for the scalar/pullback calculation

The coordinates are constructed from the ordinary scalar/pullback chain map and a coherent
quotient presentation.

## References

* Stacks Project, Tags 06YY, 07A4 and 0941.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [-instance] WeilConjectures.sfAbSheafify WeilConjectures.sfAbBijective
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace WeilConjectures.ScalarExtensionTower

variable (l : ℕ) [Fact l.Prime]
variable (E : Type u) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  (L : Type u) [Field L] [Algebra ℚ_[l] L] [FiniteDimensional ℚ_[l] L]
  (ι : E →ₐ[ℚ_[l]] L)

attribute [local irreducible] completedIntegralCommRingSheafUnrestricted
  integralScalarReduction scalarReductionExtension integralOrdinaryScalar
  completedIntegralCommRingProjectionUnrestricted constantSheaf HasDerivedCategory.standard
  unrestrictedIntegralTensorSection integralOrdinaryTensorSection integralScalarTensorSection

attribute [local implicit_reducible] integralCoefficientCommRingSheaf integralCoefficientSheaf
  unrestrictedIntegralReductionFunctor
  SemilinearSections.systemRing coefficientSequenceCommRingSheaf coefficientSequenceCommRingPresheaf

/-- Transport a whole-system map to fixed strict Roos coordinates.
Every factor is specified; no realization model of scalar extension or pullback
occurs in this construction. -/
def scalarPullbackRoosCoordinate
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : (integralOperationsGoodComplex.{u, u} l E Y).FullSubcategory)
    (C : CochainComplex (coefficientSequenceModules.{u, u} l E Y) ℤ)
    (SE : CoefficientDerivedSystemCalculus.{u, u} l E Y)
    (ρ : IntegralComparisonRoosModel.{u, u} l L X)
    (K : DerivedCategory (scalarReductionSource.{u, u} l E Y))
    (eP : DerivedCategory.Q.obj P.obj ≅ K)
    (eC : SE.reduction.obj (DerivedCategory.Q.obj P.obj) ≅ DerivedCategory.Q.obj C)
    (q :
    (((coefficientSequenceRestriction.{u, u} l L X).mapHomologicalComplex (.up ℤ)).obj
      ((((integralComparisonSequencePullback.{u, u} l L f).mapHomologicalComplex (.up ℤ)).obj
        (((integralComparisonSequenceScalarModel.{u, u} l E L ι Y).E.mapHomologicalComplex
          (.up ℤ)).obj C)))).asFunctor ≅
      (integralOperationsPullbackTowerFunctor.{u, u} l L f).obj
        (((integralOrdinaryScalar l E L ι Y).mapHomologicalComplex (.up ℤ)).obj P.obj)) :
    (coefficientSequenceLimit.{u, u} l L X).obj
      ((integralComparisonDerivedSequenceScalar.{u, u} l E L ι X).obj
        ((integralComparisonDerivedSequencePullback.{u, u} l E f).obj (SE.reduction.obj K))) ⟶
      DerivedCategory.Q.obj ((integralOperationsPullbackComplexFunctor.{u, u} l L f).obj
        (((integralOrdinaryScalar l E L ι Y).mapHomologicalComplex (.up ℤ)).obj P.obj)) :=
  (coefficientSequenceLimit.{u, u} l L X).map
    ((integralComparisonDerivedSequenceScalar.{u, u} l E L ι X).map
        ((integralComparisonDerivedSequencePullback.{u, u} l E f).map
          (SE.reduction.map eP.inv ≫ eC.hom)) ≫
      (integralComparisonDerivedSequenceScalar.{u, u} l E L ι X).map
        ((integralComparisonSequencePullback.{u, u} l E f).mapDerivedCategoryFactors.hom.app C) ≫
      (integralComparisonSequenceScalarModel.{u, u} l E L ι X).ε.app
        (((integralComparisonSequencePullback.{u, u} l E f).mapHomologicalComplex (.up ℤ)).obj C) ≫
      DerivedCategory.Q.map ((NatIso.mapHomologicalComplex
        (integralComparisonSequenceScalarPullback.{u, u} l E L ι f) (.up ℤ)).hom.app C)) ≫
    (integralComparisonRoosBridge.{u, u} l L X ρ _).hom ≫
    DerivedCategory.Q.map (integralOperationsRoosFunctor.map q.hom)

/-- The fixed ordinary scalar/pullback chain map, transported only at its source. -/
def scalarPullbackRoosChain {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : (integralOperationsGoodComplex.{u, u} l E Y).FullSubcategory)
    (K : DerivedCategory (scalarReductionSource.{u, u} l E Y))
    (eP : DerivedCategory.Q.obj P.obj ≅ K)
    (hF : IsSfDerivedComplete l E X ((integralDerivedPullback.{u, u} l E f).obj K)) :
    (integralScalarExtension.{u} l E L ι X).obj
        ((integralDerivedPullback.{u, u} l E f).obj K) ⟶
      DerivedCategory.Q.obj ((integralOperationsPullbackComplexFunctor.{u, u} l L f).obj
        (((integralOrdinaryScalar l E L ι Y).mapHomologicalComplex (.up ℤ)).obj P.obj)) :=
  (scalarCompletionIso l E L ι X _ hF).inv ≫
    (integralOrdinaryDerivedScalar l E L ι X).map
      ((integralDerivedPullback.{u, u} l E f).map eP.inv) ≫
    (integralOrdinaryDerivedScalar l E L ι X).map
      ((integralDerivedPullbackComparison.{u, u} l E f).hom.app P) ≫
    (integralOrdinaryScalar l E L ι X).mapDerivedCategoryFactors.hom.app
      ((integralOperationsPullbackComplexFunctor.{u, u} l E f).obj P.obj) ≫
    DerivedCategory.Q.map (scalarPullbackChain l E L ι f P.obj)

/-- The nested scalar/pullback strict quotient coordinates exist.
This statement involves no completed
comparison map and no scalar or pullback realization model. -/
theorem scalarPullbackRoosCoordinates_exists
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : (integralOperationsGoodComplex.{u, u} l E Y).FullSubcategory)
    (C : CochainComplex (coefficientSequenceModules.{u, u} l E Y) ℤ)
    (SE : CoefficientDerivedSystemCalculus.{u, u} l E Y)
    (eC : SE.reduction.obj (DerivedCategory.Q.obj P.obj) ≅ DerivedCategory.Q.obj C)
    (κ : ∀ n : ℕ,
      ((coefficientSequenceEvaluation.{u, u} l E Y n).mapHomologicalComplex (.up ℤ)).obj C ≅
        (unrestrictedIntegralFiniteComplex.{u, u} l E Y n).obj P.obj)
    (hp : CoefficientReductionPresentation.{u, u} l E Y SE.toCoefficientDerivedSystemReduction
      P.obj P.property.1 C eC κ)
    (hc : IsIntegralComparisonPresentationCoherent.{u, u} l E Y SE P.obj C eC κ) :
    ∃ q :
    (((coefficientSequenceRestriction.{u, u} l L X).mapHomologicalComplex (.up ℤ)).obj
      ((((integralComparisonSequencePullback.{u, u} l L f).mapHomologicalComplex (.up ℤ)).obj
        (((integralComparisonSequenceScalarModel.{u, u} l E L ι Y).E.mapHomologicalComplex
          (.up ℤ)).obj C)))).asFunctor ≅
      (integralOperationsPullbackTowerFunctor.{u, u} l L f).obj
        (((integralOrdinaryScalar l E L ι Y).mapHomologicalComplex (.up ℤ)).obj P.obj),
      ScalarPullbackQuotientFormula l E L ι f P C κ q := by
  classical
  have _ := hp
  obtain ⟨ME⟩ := CompletionUnit.ordinaryModel_exists l E Y
  obtain ⟨ML⟩ := CompletionUnit.ordinaryModel_exists l L Y
  rw [IsIntegralComparisonPresentationCoherent] at hc
  obtain ⟨b, hb, _⟩ := hc
  obtain ⟨a, _, hκ⟩ := coherentQuotientOrdinaryLift l E Y ME P.obj C κ b hb
  obtain ⟨A, hA, hTensor⟩ := OrdinaryScalarTowerProof.fixedSystems_exists l E L ι Y
  obtain ⟨ρ, hρ, _⟩ := coefficientScalarCochainEvaluation l E L ι Y A
  obtain ⟨d⟩ := coefficientExtensionFiniteAssociation_exists l E L ι Y A
  obtain ⟨v, hv⟩ := scalarOrdinaryPresentationCoordinates l E L ι Y A ME ML ρ hρ
    d.association d.association_section (integralComparisonSequenceScalarModel l E L ι Y).E
    hA P.obj C a κ hκ
  let SP := ((integralOrdinaryScalar l E L ι Y).mapHomologicalComplex (.up ℤ)).obj P.obj
  let D := ((integralComparisonSequenceScalarModel l E L ι Y).E.mapHomologicalComplex
    (.up ℤ)).obj C
  let κL (n : ℕ) :
      ((coefficientSequenceEvaluation l L Y n).mapHomologicalComplex (.up ℤ)).obj D ≅
        (unrestrictedIntegralFiniteComplex l L Y n).obj SP :=
    ((coefficientSequenceEvaluation l L Y n).mapHomologicalComplex (.up ℤ)).mapIso v ≪≫
      (NatIso.mapHomologicalComplex (ML.evaluation n) (.up ℤ)).app SP
  have hκL (n : ℕ) :
      ((coefficientSequenceEvaluation l L Y n).mapHomologicalComplex (.up ℤ)).mapIso
        v.symm ≪≫ κL n =
        (NatIso.mapHomologicalComplex (ML.evaluation n) (.up ℤ)).app SP := by
    simp only [κL, Functor.mapIso_symm, Iso.symm_self_id_assoc]
  obtain ⟨θ, hθ⟩ := ordinaryQuotientPullbackTowerComparison l L f ML
  let T := (integralComparisonSequencePullback l L f).mapHomologicalComplex (.up ℤ) ⋙
    (coefficientSequenceRestriction l L X).mapHomologicalComplex (.up ℤ) ⋙
    HomologicalComplex.complexOfFunctorsToFunctorToComplex
  refine ⟨T.mapIso v ≪≫ θ.app SP, ?_⟩
  intro n i U x
  let y := integralComparisonSequenceTensorSection l E L ι Y (C.X i) (op (n, U)) 1
    (integralComparisonSequenceSection l E Y (C.X i) n (op U)
      (((κ n).inv.f i).val.app (op U)
        (unrestrictedIntegralTensorSection l E Y n (P.obj.X i) (op U) 1 x)))
  have hy := hTensor (C.X i) (op (n, U)) 1
    (integralComparisonSequenceSection l E Y (C.X i) n (op U)
      (((κ n).inv.f i).val.app (op U)
        (unrestrictedIntegralTensorSection l E Y n (P.obj.X i) (op U) 1 x)))
  have hn := hv n i (op U) x y (by simpa only [one_smul] using hy)
  exact (hθ SP D v.symm κL hκL n i U y).trans
    (congrArg (integralOperationsPullbackGenerator l L f n
      (((unrestrictedIntegralFiniteComplex l L Y n).obj SP).X i) U) hn)

/-- Scalar derived extension computes on the pulled coherent quotient complex. -/
theorem scalarPullbackQuotient_computes {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : (integralOperationsGoodComplex.{u, u} l E Y).FullSubcategory)
    (C : CochainComplex (coefficientSequenceModules.{u, u} l E Y) ℤ)
    (κ : ∀ n : ℕ,
      ((coefficientSequenceEvaluation.{u, u} l E Y n).mapHomologicalComplex (.up ℤ)).obj C ≅
        (unrestrictedIntegralFiniteComplex.{u, u} l E Y n).obj P.obj) :
    IsIso ((integralComparisonSequenceScalarModel.{u, u} l E L ι X).ε.app
      (((integralComparisonSequencePullback.{u, u} l E f).mapHomologicalComplex (.up ℤ)).obj
        C)) := by
  have hk : CochainComplex.IsKFlatIndependentCoefficients
      (R := coefficientSequenceCommRingSheaf.{u, u} l E Y) C := by
    apply WeilConjectures.kflat_of_levels l E Y
    intro n
    exact SheafOfModules.kFlat_iso_independent (integralCoefficientCommRingSheaf l E Y n)
      (κ n).symm ((coefficientTensorModelPreservation l E Y).1 P.obj P.property.1 n)
  have hf : ∀ i : ℤ, SheafOfModules.IsFlatOnSite
      (J := coefficientSequenceTopology (Scheme.ProEt.topology Y))
      (R := coefficientSequenceCommRingSheaf.{u, u} l E Y) (C.X i) := by
    intro i
    apply WeilConjectures.flat_of_levels l E Y
    intro n
    apply SheafOfModules.flatOnSite_of_iso (integralCoefficientCommRingSheaf l E Y n)
      ((HomologicalComplex.eval _ _ i).mapIso (κ n)).symm
    exact WeilConjectures.flat_extension l E Y n (P.obj.X i) (P.property.2 i)
  exact (integralComparisonSequenceScalarModel.{u, u} l E L ι X).computes _
    (WeilConjectures.sequencePullback_kflatgood l E f C hk hf)

end WeilConjectures.ScalarExtensionTower
