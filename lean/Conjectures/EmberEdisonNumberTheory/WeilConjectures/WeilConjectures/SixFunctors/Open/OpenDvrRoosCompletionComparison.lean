/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Open.OpenQuotientKoszulModels
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Open.OpenDvrAugmentedTowerComparison
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.CompletedCoefficientPushforward.CompletedReductionAugmentationIso
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.IntegralOnSlice.IntegralDerivedOperationsOnSlices
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Supporting.RoosIntrinsicCompletenessEquivalence
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.StrictRoosDerivation
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.StrictRoosModel
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Limits.TowerTransitionEndomorphism
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RoosComplex
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedCategory.TowerLimit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModulesGrothendieckOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SiteCoveringAxioms
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteKInjectiveResolutionsOfUniverses
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Generator.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomotopyCategory.Products
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Triangulated.DerivedLimit
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.RGammaDerivedLimit
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedToposDerivedPushforwardComposition
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Ringed.RingedToposMorphismSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteKInjectiveResolutions
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Flat
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolution
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedToposKFlatPullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AlgebraicInverseImage
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Sites.Whiskering
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GeometricModuleConstruction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedToposRingData
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdjunctionRingOperations
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.CategoryTheory.Monoidal.CommGrp_
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Monoidal.Mod
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GeometricModuleTransport
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Limits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GeometricRingTransport
import Mathlib.CategoryTheory.Sites.Limits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SheavesAlgebraicStructuresRingCore
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SheafRingObjectReconstruction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.FiniteProductRingFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.Module.ModulePullbackPushforwardAdjunctionSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.Additive
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.RingedToposFlatPullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AlgebraicInverseImageOfUniverses
import Mathlib.CategoryTheory.Types.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatAlgebraicInverseImageOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatEquationalCriterionOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatLocalRelationsOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.WeakSheafifyAddCommGrpLeftExact
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.InverseImageLocalFamilies
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.ScalarTensorComparisonOfUniverses
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorMappingCone
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedToposAdaptedFlatResolution
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedToposPullbackFilteredColimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedToposAcyclicKFlatPullback
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.RingedTopoiDerivedPullback
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ChangeOfRingsKFlatQuasiIso
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFromResolvingClass
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Sites.Abelian
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.MonoidalClosed
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.ShortExactPullback

/-!
# The normalized DVR quotient completion and integral Roos completion

We show that the normalized DVR quotient completion, including its unit, is transported to the
integral Roos completion.

## Implementation details

On a flat-term K-flat representative, the finite comparisons identify each quotient tensor
module with the corresponding integral quotient module, compatibly with transitions and the
augmentation. The projection-normalized limit comparison identifies the total inverse limits,
and exact countable products on the pro-étale site identify the total limit with the signed
integral Roos complex. Localization extends the unit equation to every object. No completeness
hypothesis or choice of generator of the ideal is used.

## References

* [Stacks: Tags 093M and 0941]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures
attribute [-instance] IntegralOnSlice.abSheafify IntegralOnSlice.abLocallyBijective
  IntegralOnSlice.hasDerived integralOperationsAbSheafify integralOperationsAbLocallyBijective
  integralOperationsSiteSmall integralOperationsCommHasDerivedCategory
  CompletedCoefficientPushforward.modAbelian CompletedCoefficientPushforward.hasDerived in
attribute [local instance 3000] integralTowerHasDerivedCategory in
private theorem dvrRoosRepresentativeComparison
    (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
    [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] (T : Scheme.{u})
    (Q : IntegralOnSlice.Cx.{u, u} l E T none)
    (B : CochainComplex (ℕᵒᵖ ⥤ scalarReductionSource.{u, u} l E T) ℤ)
    (e : B.asFunctor ≅ (IntegralOnSlice.tower.{u, u} l E T none).obj Q)
    (a : Q ⟶ ((lim : (ℕᵒᵖ ⥤ scalarReductionSource.{u, u} l E T) ⥤ _).mapHomologicalComplex
      (.up ℤ)).obj B)
    (ha : ∀ n : ℕ,
      a ≫ (NatTrans.mapHomologicalComplex (lim.π (op n)) (.up ℤ)).app B ≫
        e.hom.app (op n) = ((IntegralOnSlice.augmentation.{u, u} l E T none).app Q).app (op n)) :
    ∃ j : (coefficientConstantTowerLimit.{u, u} l E T).obj (DerivedCategory.Q.obj B) ≅
        DerivedCategory.Q.obj (IntegralOnSlice.roos.{u, u} l E T none |>.obj Q),
      (DerivedCategory.Q.map a ≫ derivedLimitComplexComparison
        (lim : (ℕᵒᵖ ⥤ scalarReductionSource.{u, u} l E T) ⥤ _)
        (coefficientConstantTowerLimit.{u, u} l E T)
        (lim : (ℕᵒᵖ ⥤ scalarReductionSource.{u, u} l E T) ⥤ _).rightDerivedFunctorUnit B) ≫ j.hom =
        DerivedCategory.Q.map (IntegralOnSlice.roosUnit.{u, u} l E T none Q) := by
  classical
  let A := scalarReductionSource.{u, u} l E T
  let L : (ℕᵒᵖ ⥤ A) ⥤ A := lim
  let RF := coefficientConstantTowerLimit.{u, u} l E T
  let η : L.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ RF :=
    { app := L.rightDerivedFunctorUnitQ
      naturality := fun {_ _} f ↦ L.rightDerivedFunctorUnitQ_naturality f }
  have hηapp (I : CochainComplex (ℕᵒᵖ ⥤ A) ℤ) :
      derivedLimitComplexComparison L RF L.rightDerivedFunctorUnit I = η.app I := by
    simp [η, derivedLimitComplexComparison, Functor.rightDerivedFunctorUnitQ,
      Functor.mapHomotopyCategoryFactors, Quotient.lift.isLift_inv]
    rfl
  have hη : RF.IsRightDerivedFunctor η (HomologicalComplex.quasiIso _ (.up ℤ)) := by
    apply (CategoryTheory.derives L).isRightDerivedFunctor_of_isIso
    intro I
    have := I.property
    change IsIso (L.rightDerivedFunctorUnitQ I.obj)
    rw [Functor.rightDerivedFunctorUnitQ_eq]
    infer_instance
  let : HasExactLimitsOfShape (Discrete ℕ)
      (ringedSiteModules.{u + 1} (completedIntegralCoefficientSheafUnrestricted.{u, u} l E T)) :=
    ProEt.products_exact.{u, u, 0} T
      (completedIntegralCoefficientSheafUnrestricted.{u, u} l E T) ℕ
  obtain ⟨CF, κ, hCF, _⟩ := strictRoosDerivation.{u + 1, u, u, u + 2}
    (ProEt.topology T) (completedIntegralCoefficientSheafUnrestricted.{u, u} l E T)
    (fun U x y ↦ completedIntegralCoefficient_mul_commUnrestricted l E T U x y)
  let := hCF
  let limIso := CompletedCoefficientPushforward.limitModelIso (B := A)
  let α := (Functor.isoWhiskerRight limIso.symm DerivedCategory.Q).hom ≫ η
  let W := HomologicalComplex.quasiIso (ℕᵒᵖ ⥤ A) (.up ℤ)
  let : (DerivedCategory.Q (C := ℕᵒᵖ ⥤ A)).IsLocalization W := by
    dsimp only [W]
    infer_instance
  let : (DerivedCategory.Q (C := ℕᵒᵖ ⥤ ringedSiteModules.{u + 1}
      (completedIntegralCoefficientSheafUnrestricted.{u, u} l E T))).IsLocalization W := by
    exact inferInstanceAs ((DerivedCategory.Q (C := ℕᵒᵖ ⥤ ringedSiteModules.{u + 1}
      (completedIntegralCoefficientSheafUnrestricted.{u, u} l E T))).IsLocalization
        (HomologicalComplex.quasiIso _ (.up ℤ)))
  let : CF.IsRightDerivedFunctor (roosDerivedUnit κ) W := by exact hCF
  have hα : RF.IsRightDerivedFunctor α W := by
    rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
    exact (Functor.isLeftKanExtension_iff_of_iso₂ α η
      (Functor.isoWhiskerRight limIso.symm DerivedCategory.Q) (Iso.refl _)
      (by simp [α])).mpr
        (Functor.IsRightDerivedFunctor.isLeftKanExtension RF η W)
  let ρ := CF.rightDerivedUnique RF (roosDerivedUnit κ) α W
  have hn : DerivedCategory.Q.map (roosι B) ≫ κ.hom.app B ≫
      ρ.hom.app (DerivedCategory.Q.obj B) = α.app B := by
    have h := CF.rightDerivedNatTrans_app RF (roosDerivedUnit κ) α W (𝟙 _) B
    simpa [ρ, Functor.rightDerivedUnique, Functor.rightDerivedNatIso,
      roosDerivedUnit, roosInclusion, roosLimitFunctor,
      Functor.rightDerivedNatTrans, Category.assoc] using h
  have hunit : DerivedCategory.Q.map (limIso.hom.app B ≫ roosι B) ≫
      κ.hom.app B ≫ ρ.hom.app (DerivedCategory.Q.obj B) = η.app B := by
    simp only [Functor.map_comp, Category.assoc, hn]
    dsimp only [α, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Iso.symm_hom]
    rw [← Category.assoc, ← Functor.map_comp, limIso.hom_inv_id_app,
      DerivedCategory.Q.map_id, Category.id_comp]
  have haug (n : ℕ) : a ≫ limIso.hom.app B ≫ limit.π B.asFunctor (op n) ≫
      e.hom.app (op n) = ((IntegralOnSlice.augmentation.{u, u} l E T none).app Q).app (op n) := by
    dsimp only [limIso]
    rw [← Category.assoc (CompletedCoefficientPushforward.limitModelIso.hom.app B),
      CompletedCoefficientPushforward.limitModel_hom_π]
    exact ha n
  have hchain : a ≫ limIso.hom.app B ≫ roosι B =
      IntegralOnSlice.roosUnit.{u, u} l E T none Q ≫ integralOperationsRoosMap e.inv := by
    let v := IntegralOnSlice.productAugmentation.{u, u} l E T none Q
    let z := Pi.lift (fun n : ℕ ↦ limit.π B.asFunctor (op n))
    let m := Limits.Pi.map (fun n : ℕ ↦ e.inv.app (op n))
    have hz : z ≫ roosU B = 0 := by
      apply Pi.hom_ext
      intro n
      simp [z, roosU, towerTransitionEndomorphism, towerProductShift,
        Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, limit.w]
    have hv : v ≫ towerTransitionEndomorphism
        (integralOperationsTowerStep ((IntegralOnSlice.tower l E T none).obj Q)) = 0 := by
      apply CochainComplex.HomComplex.Cochain.ofHom_injective
      simpa only [CochainComplex.HomComplex.δ_zero, zero_add,
        CochainComplex.HomComplex.Cochain.ofHom_zero] using
        IntegralOnSlice.roosUnit_condition.{u, u} l E T none Q
    have hprod : (a ≫ limIso.hom.app B) ≫ z = v ≫ m := by
      apply Pi.hom_ext
      intro n
      simp only [z, v, m, Category.assoc, Pi.map_π, Pi.lift_comp_π,
        Pi.lift_comp_π_assoc, IntegralOnSlice.productAugmentation]
      apply (cancel_mono (e.hom.app (op n))).1
      simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using haug n
    unfold integralOperationsRoosMap
    rw [arrowConeMap, ← Category.assoc a]
    exact completedCoconeLift_natural A _ _ m m (integralOperationsRoos_square e.inv)
      (a ≫ limIso.hom.app B) v z hv hz hprod
  let s := integralOperationsRoosFunctor.mapIso e
  let j := (ρ.app (DerivedCategory.Q.obj B)).symm ≪≫ (κ.app B).symm ≪≫
    DerivedCategory.Q.mapIso s
  refine ⟨j, ?_⟩
  rw [hηapp]
  change (DerivedCategory.Q.map a ≫ η.app B) ≫ j.hom = _
  rw [← hunit]
  simp only [j, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  erw [← Category.assoc, hchain]
  change (IntegralOnSlice.roosUnit.{u, u} l E T none Q ≫ s.inv) ≫ s.hom = _
  erw [Category.assoc, s.inv_hom_id, Category.comp_id]

attribute [-instance] IntegralOnSlice.abSheafify IntegralOnSlice.abLocallyBijective
  IntegralOnSlice.hasDerived integralOperationsAbSheafify integralOperationsAbLocallyBijective
  integralOperationsSiteSmall integralOperationsCommHasDerivedCategory
  CompletedCoefficientPushforward.modAbelian CompletedCoefficientPushforward.hasDerived in
attribute [local instance 3000] integralTowerHasDerivedCategory in
/-- The quotient completion, including its unit, is transported to integral Roos completion. -/
theorem openDvrRoosCompletionComparison
    (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
    [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    (d : AdicCoefficientDatum (Padic.coefficientExtensionIntegers l E))
    (T : Scheme.{u}) (C : OpenDvrCoefficientModel l E d T)
    (P : DerivedCategory (scalarReductionSource.{u, u} l E T)) :
    ∃ j : (completedAdicReduction T d ⋙ reconstructionRlim T d).obj
        (C.derived.functor.obj P) ≅
        C.derived.functor.obj ((IntegralOnSlice.completion l E T none).obj P),
      (reconstructionCompletionUnit T d).app (C.derived.functor.obj P) ≫ j.hom =
        C.derived.functor.map ((IntegralOnSlice.completionUnit l E T none).app P) := by
  classical
  let F := C.derived.functor
  let H := completedAdicReduction T d ⋙ reconstructionRlim T d
  let G := IntegralOnSlice.completion.{u, u} l E T none
  let ν := IntegralOnSlice.completionUnit.{u, u} l E T none
  obtain ⟨Q, f, hQ, hflat, hf, _⟩ :=
    CochainComplex.exists_isKFlatResolutionIndependentCoefficients
      (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T)
      (DerivedCategory.Q.objPreimage P)
  let := hf
  let e : DerivedCategory.Q.obj Q ≅ P :=
    asIso (DerivedCategory.Q.map f) ≪≫ DerivedCategory.Q.objObjPreimageIso P
  have hsite : ∀ i : ℤ, SheafOfModules.IsFlatOnSite.{u + 1, u, u + 1, u + 1}
      (R := completedIntegralCommRingSheafUnrestricted.{u, u} l E T) (Q.X i) := by
    intro i
    exact (exactFunctor _ _).prop_of_iso
      (SheafOfModules.siteSheafTensorRightIso
        (completedIntegralCommRingSheafUnrestricted.{u, u} l E T) (Q.X i)).symm (hflat i)
  let Qgood : (IntegralOnSlice.Good.{u, u} l E T none).FullSubcategory :=
    ⟨Q, hQ, hsite⟩
  let S := openDvrSystem l E T
  obtain ⟨A⟩ := openDvrAugmentedTowerComparison l E d T C S
  obtain ⟨B, a, κ, b, τ, _, _, haug, hunit⟩ := A.representative Q hQ hsite
  let L : (ℕᵒᵖ ⥤ scalarReductionSource.{u, u} l E T) ⥤ _ := lim
  let β := ((constLimAdj : (Functor.const ℕᵒᵖ : scalarReductionSource.{u, u} l E T ⥤ _) ⊣
    lim).mapHomologicalComplex (.up ℤ)).unit.app Q ≫
      (L.mapHomologicalComplex (.up ℤ)).map a
  have hβ (i : ℤ) (n : ℕ) : β.f i ≫ limit.π (B.X i) (op n) =
      (a.f i).app (op n) := by
    dsimp only [β, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
    rw [Adjunction.mapHomologicalComplex_unit_app_f]
    change (constLimAdj.unit.app (Q.X i) ≫ L.map (a.f i)) ≫ _ = _
    dsimp only [L]
    erw [Category.assoc, limMap_π, ← Category.assoc]
    simp [constLimAdj]
  have htower : (IntegralOnSlice.tower.{u, u} l E T none).obj Q =
      unrestrictedIntegralComplexTower.{u, u} l E T Q := by
    rw [integralGlobalTower]
    rfl
  let κ' := κ ≪≫ (eqToIso htower).symm
  have hlegs (n : ℕ) :
      β ≫ (NatTrans.mapHomologicalComplex (lim.π (op n)) (.up ℤ)).app B ≫
        κ'.hom.app (op n) =
      ((IntegralOnSlice.augmentation.{u, u} l E T none).app Q).app (op n) := by
    have hn := eq_of_heq (haug n)
    rw [integralGlobalUnit]
    simp only [κ', Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, eqToIso.inv,
      eqToHom_app, eqToHom_refl, Category.comp_id]
    apply HomologicalComplex.hom_ext
    intro i
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      ← Category.assoc]
    erw [hβ]
    exact congrArg (fun z ↦ z.f i) hn
  obtain ⟨jB, hjB⟩ := dvrRoosRepresentativeComparison l E T Q B κ' β hlegs
  let c := (IntegralOnSlice.completionComparison.{u, u} l E T none).app Qgood
  have hc : ν.app (DerivedCategory.Q.obj Q) ≫ c.hom =
      DerivedCategory.Q.map (IntegralOnSlice.roosUnit.{u, u} l E T none Q) :=
    (IntegralOnSlice.completionUnit_existsUnique.{u, u} l E T none).exists.choose_spec Qgood
  let jQ : H.obj (F.obj (DerivedCategory.Q.obj Q)) ≅
      F.obj (G.obj (DerivedCategory.Q.obj Q)) :=
    (reconstructionRlim T d).mapIso (A.tower.app (DerivedCategory.Q.obj Q)) ≪≫
      A.rlim.app ((coefficientSequenceDerivedRestriction.{u, u} l E T).obj
        (S.reduction.obj (DerivedCategory.Q.obj Q))) ≪≫
      F.mapIso ((coefficientConstantTowerLimit.{u, u} l E T).mapIso b ≪≫ jB ≪≫ c.symm)
  have hjQ : (reconstructionCompletionUnit T d).app (F.obj (DerivedCategory.Q.obj Q)) ≫
      jQ.hom = F.map (ν.app (DerivedCategory.Q.obj Q)) := by
    simp only [jQ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
      Functor.map_comp]
    erw [reassoc_of% (A.unit (DerivedCategory.Q.obj Q)), reassoc_of% hunit]
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    erw [← Category.assoc, hjB, ← hc, Category.assoc, c.hom_inv_id, Category.comp_id]
  let j := H.mapIso (F.mapIso e.symm) ≪≫ jQ ≪≫ F.mapIso (G.mapIso e)
  refine ⟨j, ?_⟩
  change (reconstructionCompletionUnit T d).app (F.obj P) ≫
    (H.map (F.map e.inv) ≫ jQ.hom ≫ F.map (G.map e.hom)) = F.map (ν.app P)
  rw [← Category.assoc, ← Category.assoc,
    ← (reconstructionCompletionUnit T d).naturality (F.map e.inv)]
  simp only [Functor.id_map, Category.assoc]
  erw [reassoc_of% hjQ]
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  have hn := ν.naturality e.inv
  dsimp only [Functor.id_map] at hn
  erw [reassoc_of% hn]
  simp

end WeilConjectures
