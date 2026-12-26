/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Open.OpenQuotientKoszulModels
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.TraceFormula.CompletionUnit.CompletionUnitModels
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingIsomorphismTensorTransport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ScalarHomOrdinary.ScalarHomOrdinaryTensorComparisonSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainTensorUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Site.SiteTensorFunctorialitySupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.Monoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.ProEtaleCoefficients.PreservesTotalTensorKFlatQuasiIsoSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SiteCoveringAxioms
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.RingTheory.Flat.CategoryTheory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainInverseComparison
import Mathlib.Algebra.Category.Ring.Limits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AlgebraicInverseImage
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Adjunction.Limits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdjunctionRingOperations
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GeometricModuleConstruction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedToposRingData
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Ringed.RingedToposMorphismSupplement
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.CategoryTheory.Monoidal.CommGrp_
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Monoidal.Mod
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GeometricModuleTransport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.CochainComparisonMonoidalEquationsSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.CochainTensorCoherenceDataSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.ModuleTensorGenerators
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SecSmoothPurity.CochainCoefficientArrowsSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomotopyCategory.Braided
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Monoidal.MapHomologicalComplex
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.PreservesFlat
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Ringed.RingedDerivedTensorNativeSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.BraidedLocalizationSquare
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Monoidal.OplaxOfLaxSquare
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Constant.ConstantTowerNormalization

/-!
# The natural derived DVR tower comparison on resolutions

We construct a natural derived tower isomorphism from ordinary tensor transport and a
flat-resolution comparison.

## Implementation details

Both the completed-adic reduction counit (after scalar restriction and coefficient transport)
and the given comparison target the same localized ordinary tensor tower, and both are
isomorphisms on K-flat complexes. Since flat-term K-flat complexes resolve every complex, the
comparison on a resolving class extends to a natural isomorphism. No adjunction-unit
normalization, augmentation or total-limit map is used.

## References

* [Stacks: Tag 06XN]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures
variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
attribute [local irreducible] HasDerivedCategory.standard Functor.rightDerivedFunctor

local instance (priority := 10000) towerComparisonSequenceSmall (T : Scheme.{u}) :
    EssentiallySmall.{u + 1} (ℕ × T.ProEt) :=
  coefficientSequenceEssentiallySmall.{u, 0} T

private def reductionComplexCounitNat
    {B D : Type*} [Category B] [Abelian B] [Category D] [Abelian D]
    [HasDerivedCategory B] [HasDerivedCategory D]
    {F : B ⥤ D} [F.Additive] {P : CochainComplex B ℤ → Prop}
    (R : DerivedReductionModelData F P) :
    DerivedCategory.Q ⋙ R.reduction ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.whiskerRight (DerivedCategory.quotientCompQhIso B).inv R.reduction ≫
    Functor.whiskerLeft (HomotopyCategory.quotient B (.up ℤ)) R.counit ≫
    Functor.whiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).hom DerivedCategory.Qh ≫
    Functor.whiskerLeft (F.mapHomologicalComplex (.up ℤ))
      (DerivedCategory.quotientCompQhIso D).hom

private theorem goodResolutions (T : Scheme.{u})
    (Q : CochainComplex (scalarReductionSource.{u, u} l E T) ℤ) :
    ∃ (P : CochainComplex (scalarReductionSource.{u, u} l E T) ℤ) (s : P ⟶ Q),
      (CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
        (J := ProEt.topology T)
        (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) P ∧
        ∀ i : ℤ, SheafOfModules.IsFlatOnSite.{u + 1, u, u + 1, u + 1}
          (J := ProEt.topology T)
          (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) (P.X i)) ∧
      QuasiIso s := by
  obtain ⟨P, s, hP, hflat, hs, _⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients
      (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) Q
  refine ⟨P, s, ⟨hP, ?_⟩, hs⟩
  intro i
  exact (exactFunctor _ _).prop_of_iso
    (SheafOfModules.siteSheafTensorRightIso
      (completedIntegralCommRingSheafUnrestricted.{u, u} l E T) (P.X i)).symm (hflat i)

private theorem coefficientKFlatTransport
    (d : AdicCoefficientDatum (Padic.coefficientExtensionIntegers l E))
    (T : Scheme.{u}) (C : OpenDvrCoefficientModel l E d T)
    (Q : CochainComplex (scalarReductionSource.{u, u} l E T) ℤ)
    (hQ : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T)
      (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) Q) :
    CochainComplex.IsAcyclicTensorKFlat (R := completedAdicCommRing T d)
      (C.complexes.obj Q) := by
  obtain ⟨Riso⟩ := SheafOfModules.ringIso_tensor_transport C.completed
  have h := (Riso.kflat_iff Q).mpr hQ
  apply (CochainComplex.isKFlatIndependentCoefficients_iff_isKFlat
    (R := completedAdicCommRing T d) (C.complexes.obj Q)).mp
  simpa only [OpenDvrCoefficientModel.complexes, C.modules_functor] using h

/-- Ordinary tensor transport and a flat-resolution comparison give a natural derived tower iso. -/
theorem openDvrDerivedTowerComparison
    (d : AdicCoefficientDatum (Padic.coefficientExtensionIntegers l E))
    (T : Scheme.{u}) (C : OpenDvrCoefficientModel l E d T)
    (S : CoefficientDerivedSystemCalculus.{u, u} l E T)
    (M : CompletionUnit.OrdinaryModel l E T)
    (ν : C.modules.functor ⋙ completedAdicOrdinaryTower T d ≅
      M.tensor ⋙ coefficientSequenceRestriction.{u, u} l E T ⋙ C.ordinaryTowers)
    (ε : DerivedCategory.Q ⋙ S.reduction ⟶ M.quotient l E T ⋙ DerivedCategory.Q)
    (hε : ∀ Q : CochainComplex (scalarReductionSource.{u, u} l E T) ℤ,
      CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
        (J := ProEt.topology T)
        (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) Q →
      (∀ i : ℤ, SheafOfModules.IsFlatOnSite.{u + 1, u, u + 1, u + 1}
        (J := ProEt.topology T)
        (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) (Q.X i)) →
      IsIso (ε.app Q)) :
    ∃ t : C.derived.functor ⋙ completedAdicReduction T d ≅
        S.reduction ⋙ coefficientSequenceDerivedRestriction.{u, u} l E T ⋙ C.towers,
      ∀ (Q : CochainComplex (scalarReductionSource.{u, u} l E T) ℤ)
        (_hQ : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
          (J := ProEt.topology T)
          (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) Q)
        (_hflat : ∀ i : ℤ, SheafOfModules.IsFlatOnSite.{u + 1, u, u + 1, u + 1}
          (J := ProEt.topology T)
          (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) (Q.X i)),
      let I := (M.quotient l E T).obj Q
      let B := (CompletionUnit.tower l E T).obj I
      (completedAdicReduction T d).map
          (C.modules.functor.mapDerivedCategoryFactors.hom.app Q) ≫
        reconstructionReductionComplexCounit T d (C.complexes.obj Q) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex ν (.up ℤ)).hom.app Q) =
      t.hom.app (DerivedCategory.Q.obj Q) ≫
        C.towers.map ((coefficientSequenceDerivedRestriction.{u, u} l E T).map
          (ε.app Q) ≫
            (Functor.mapDerivedCategoryFactors
              (coefficientSequenceRestriction.{u, u} l E T)).hom.app I) ≫
        C.ordinaryTowers.mapDerivedCategoryFactors.hom.app B := by
  classical
  let := coefficientSequenceHasDerived.{u, u} l E T
  let := coefficientConstantTowerDerived.{u, u} l E T
  let U := coefficientSequenceRestriction.{u, u} l E T
  let : U.Additive := coefficientSequenceRestriction_additive.{u, u} l E T
  let : PreservesFiniteLimits U := coefficientSequenceRestriction_limits.{u, u} l E T
  let : PreservesFiniteColimits U := coefficientSequenceRestriction_colimits.{u, u} l E T
  let χ : (DerivedCategory.Q (C := coefficientSequenceModules.{u, u} l E T)) ⋙
      coefficientSequenceDerivedRestriction.{u, u} l E T ≅
        CompletionUnit.tower.{u, u} l E T ⋙ DerivedCategory.Q :=
    U.mapDerivedCategoryFactors
  let β : (DerivedCategory.Q (C := ℕᵒᵖ ⥤ scalarReductionSource.{u, u} l E T)) ⋙
      C.towers ≅ C.towerComplexes ⋙ DerivedCategory.Q :=
    C.ordinaryTowers.mapDerivedCategoryFactors
  let νc := NatIso.mapHomologicalComplex ν (.up ℤ)
  let H := C.complexes ⋙ (completedAdicOrdinaryTower T d).mapHomologicalComplex (.up ℤ) ⋙
    DerivedCategory.Q
  let η : DerivedCategory.Q ⋙ (C.derived.functor ⋙ completedAdicReduction T d) ⟶ H :=
    Functor.whiskerRight C.modules.functor.mapDerivedCategoryFactors.hom
        (completedAdicReduction T d) ≫
      Functor.whiskerLeft C.complexes
        (reductionComplexCounitNat (completedAdicReductionData T d))
  let θ : DerivedCategory.Q ⋙
      (S.reduction ⋙ coefficientSequenceDerivedRestriction.{u, u} l E T ⋙ C.towers) ⟶ H :=
    Functor.whiskerRight ε (coefficientSequenceDerivedRestriction.{u, u} l E T ⋙ C.towers) ≫
      Functor.whiskerLeft (M.quotient l E T)
        (Functor.whiskerRight χ.hom C.towers) ≫
      Functor.whiskerLeft ((M.quotient l E T) ⋙ U.mapHomologicalComplex (.up ℤ))
        β.hom ≫
      Functor.whiskerRight νc.inv DerivedCategory.Q
  obtain ⟨t, ht, _⟩ := comparison_from_resolutions
    (fun Q ↦ CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
        (J := ProEt.topology T)
        (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) Q ∧
      ∀ i : ℤ, SheafOfModules.IsFlatOnSite.{u + 1, u, u + 1, u + 1}
        (J := ProEt.topology T)
        (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) (Q.X i))
    (goodResolutions l E T) _ _ H η θ
    (fun Q hQ ↦ by
      have := reconstructionTowerCounit_isIso T d (C.complexes.obj Q)
        (coefficientKFlatTransport l E d T C Q hQ.1)
      change IsIso ((completedAdicReduction T d).map
        (C.modules.functor.mapDerivedCategoryFactors.hom.app Q) ≫
          reconstructionReductionComplexCounit T d (C.complexes.obj Q))
      infer_instance)
    (fun Q hQ ↦ by
      have := hε Q hQ.1 hQ.2
      dsimp only [θ, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
      infer_instance)
  refine ⟨t, ?_⟩
  intro Q hQ hflat
  let I := (M.quotient l E T).obj Q
  let B := (CompletionUnit.tower l E T).obj I
  let e := U.mapDerivedCategory.map (ε.app Q) ≫ U.mapDerivedCategoryFactors.hom.app I
  let τ := νc.app Q
  have h := ht Q ⟨hQ, hflat⟩
  rw [← Category.assoc]
  change η.app Q ≫ DerivedCategory.Q.map τ.hom =
    t.hom.app (DerivedCategory.Q.obj Q) ≫ C.towers.map e ≫
      C.ordinaryTowers.mapDerivedCategoryFactors.hom.app B
  apply (cancel_mono (DerivedCategory.Q.map τ.inv)).mp
  have hcancel : DerivedCategory.Q.map τ.hom ≫ DerivedCategory.Q.map τ.inv = 𝟙 _ :=
    (DerivedCategory.Q.mapIso τ).hom_inv_id
  simp only [Category.assoc]
  rw [hcancel]
  change η.app Q ≫ 𝟙 (H.obj Q) = _
  calc
    _ = η.app Q := Category.comp_id (η.app Q)
    _ = t.hom.app (DerivedCategory.Q.obj Q) ≫ θ.app Q := h.symm
    _ = _ := by
      have hθ : θ.app Q = C.towers.map e ≫
          C.ordinaryTowers.mapDerivedCategoryFactors.hom.app B ≫
            DerivedCategory.Q.map τ.inv := by
        change C.towers.map (U.mapDerivedCategory.map (ε.app Q)) ≫
            C.towers.map (U.mapDerivedCategoryFactors.hom.app I) ≫
            C.ordinaryTowers.mapDerivedCategoryFactors.hom.app B ≫
            DerivedCategory.Q.map τ.inv =
          C.towers.map (U.mapDerivedCategory.map (ε.app Q) ≫
            U.mapDerivedCategoryFactors.hom.app I) ≫
            C.ordinaryTowers.mapDerivedCategoryFactors.hom.app B ≫
            DerivedCategory.Q.map τ.inv
        rw [Functor.map_comp, Category.assoc]
      rw [hθ]

end WeilConjectures
