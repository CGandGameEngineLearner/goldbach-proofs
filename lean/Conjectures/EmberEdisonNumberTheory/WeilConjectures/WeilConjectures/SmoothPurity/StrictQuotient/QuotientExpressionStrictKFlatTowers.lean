/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.StrictQuotient.StrictQuotientExpressions
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.StrictQuotient.QuotientExpressionCoefficientData
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionFinite
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.NumberTheory.Padics.CoefficientExtensionSupplement
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleInverseImage
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleDerivedCategory
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.Monoidal.Defs
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.LiftsGroupRingObjects
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Adjunction.LiftedCommRingBranch
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.CompletedIntegralConstantMapOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.Completed.CompletedIntegralCoefficientGerm
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SixFunctors.OrdinaryDerivedChangeOfRings
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.CanonicalTensorPullbackOfUniverses.RingedTopoiCanonicalTensorPullbackOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SemilinearSystemModels
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Coefficient.CoefficientRingedSequenceSiteSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.CoefficientClosedStructure.CoefficientRingedTensorHomModelSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.CoefficientHomRepresentativeEvaluation
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedInternalHomOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedInternalHom
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Hom
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteKInjectiveResolutionsOfUniverses
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Generator.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.QuasiIsoHomComplexMapOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplex
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplexSectionsQuasiIsoOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.SiteCoveringAxioms
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.KInjective
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomotopyCategory.Products
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Triangulated.DerivedLimit
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Sites.RGammaDerivedLimit
public import Mathlib.Algebra.Category.Grp.Abelian
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplexSectionsDerivedNaturalityOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RhomIntoKInjectiveLocal
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KInjectiveRestrictLocalizedOfUniverses
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.LocalizedRestrictionAdjunctionOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.LocalizedRestrictionExtensionExistsOfUniverses
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.ExtensionByZeroPresheaf
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Comp
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplexSectionsHomotopyNaturalityOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplexProjections
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplexSectionsCanonicalComparisonOfUniverses
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplexSectionsCochainsOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplexSectionsCochainsCommOfUniverses
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.LocalizedModuleRestrictionQuasiIsoOfUniverses
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.Continuous
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.QuasiIsoOfSectionsOfUniverses
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Homology.Functor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomComplexComponents
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.QuasiIsoHomComplexMap
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.HomTensorDegreewiseEquation
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedChangeOfRingsCochainModel
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedChangeOfRingsIndependentCoefficients
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorMappingCone
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.ShortComplex.HomologicalComplex
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFromResolvingClass
public import Mathlib.CategoryTheory.Limits.Final
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Normalized.NormalizedDVRTower
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.StrictQuotient.StrictQuotientCompletedHorizontal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.StrictQuotient.StrictQuotientLevelwiseFlatModels
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.StrictQuotient.StrictTensorAdjointConstructor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.StrictQuotient.StrictPullbackAdjointConstructor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatTotalTensorModel.KFlatTotalTensorModelSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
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
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Ringed.RingedDerivedClosedSymmetricMonoidal
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.ChangeOfRingsKFlatIndependentCoefficients
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.Algebra.Homology.TotalComplexMap
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.SmoothPurity.ChangeOfRingsTensorCancellationIndependentCoefficientsSupplement
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AlgebraicInverseImage
import all Mathlib.Algebra.Category.ModuleCat.Sheaf
import all Mathlib.Algebra.Category.Ring.Limits
import all Mathlib.Algebra.Category.Grp.Limits
import all Mathlib.CategoryTheory.Sites.Whiskering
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
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedToposAdaptedFlatResolution
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedToposPullbackFilteredColimits
import all Mathlib.CategoryTheory.Sites.PreservesSheafification
import all Mathlib.CategoryTheory.Limits.Preserves.Limits
import all Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import all Mathlib.RingTheory.Flat.CategoryTheory
import all Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.RingedToposAcyclicKFlatPullback
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
import all Mathlib.CategoryTheory.Monoidal.Closed.Basic
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Abelian.Flat.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.AmbientPullbackTensor.AmbientPullbackTensorData

/-! # Prescribed strict quotient-expression towers

For finitely many K-flat complexes with flat terms over the completed integral coefficient
ring, we construct strict towers of their ordinary reductions and interpret every finite
expression built from them by tensor products, pullbacks and units as a strict system with flat
terms which is K-flat both levelwise and as a system, together with its comparison data.

## Implementation details

The syntax retains distinct trees. Its interpretation uses the recorded ordinary sequence-site
operations. Natural-number level `n` denotes positive exponent `n + 1`. The
completed-coefficient tower is localized before evaluation. No normalization of transition
adjoints is asserted.

## References

* Stacks Project, Tags 0G7E, 07A2 and 0941.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOfSpec false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [-instance] WeilConjectures.sfAbSheafify WeilConjectures.sfAbBijective
attribute [-instance] WeilConjectures.SemilinearSections.moduleAbelian
attribute [-instance] WeilConjectures.SemilinearSections.hasDerived
attribute [-instance] WeilConjectures.SemilinearSections.abelianSheafify
attribute [-instance] WeilConjectures.SemilinearSections.locallyBijective
attribute [-instance] WeilConjectures.finiteSystemSequenceSmall
attribute [-instance] AlgebraicGeometry.ProEtale.VaryingRing.sequenceSiteSmall

universe t u
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite AlgebraicGeometry
namespace WeilConjectures.StrictQuotient

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

attribute [local irreducible] MorphismProperty.Over.pullback constantSheaf
  HasDerivedCategory.standard
  CategoryTheory.Functor.leftAdjoint coefficientFiniteReductionModel completedTowerLevelIso

private theorem system_good_iff {W : Scheme.{t}} (K : Complex l E W) :
    SystemGood l E K ↔ ∀ n : ℕ, Good l E K n :=
  (levelwiseFlatModels l E W K).symm

private theorem reduction_flat (W : Scheme.{t})
    (P : CochainComplex (scalarReductionSource l E W) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients
      (R := completedIntegralCommRingSheafUnrestricted l E W) P)
    (hf : ∀ k : ℤ, SheafOfModules.IsFlatOnSite
      (J := Scheme.ProEt.topology W)
      (R := completedIntegralCommRingSheafUnrestricted l E W) (P.X k)) (n : ℕ) :
    ∀ k : ℤ, SheafOfModules.IsFlatOnSite
      (J := Scheme.ProEt.topology W)
      (R := integralCoefficientCommRingSheaf l E W n)
      ((((scalarReductionExtension l E W n).mapHomologicalComplex (.up ℤ)).obj P).X k) := by
  let R := completedIntegralCommRingSheafUnrestricted l E W
  let := scalarReductionExtensionAdditive l E W n
  let := SheafOfModules.isMonoidal_W_independentCoefficients R
  have h := SheafOfModules.changeOfRings_isKFlat_of_flat_terms_independentCoefficients
    (completedIntegralCommRingProjectionUnrestricted l E W n) P
    (scalarReductionExtension l E W n)
    (scalarReductionExistence l E W n).choose_spec.choose
    (scalarReductionExistence l E W n).choose_spec.choose_spec.choose hP
    (fun k ↦ (exactFunctor _ _).prop_of_iso
      (SheafOfModules.siteSheafTensorRightIso R (P.X k)) (hf k))
  intro k
  exact (exactFunctor _ _).prop_of_iso
    (SheafOfModules.siteSheafTensorRightIso
      (integralCoefficientCommRingSheaf l E W n) _).symm (h.2 k)

private theorem unit_system_good (W : Scheme.{t}) :
    SystemGood l E (𝟙_ (Complex l E W)) := by
  let R := coefficientSequenceCommRingSheaf l E W
  let := SheafOfModules.isMonoidal_W_independentCoefficients R
  let := SheafOfModules.monoidalCategory R
  let := SheafOfModules.preservesZeroMorphisms_curriedTensor_independentCoefficients R
  let := SheafOfModules.preservesZeroMorphisms_curriedTensor_obj_independentCoefficients R
  let := SheafOfModules.tensorPreadditive R
  constructor
  · intro T hT k
    exact (hT k).of_iso (ρ_ T).symm
  · intro k
    have hf : ObjectProperty.flat ((𝟙_ (Complex l E W)).X k) := by
      by_cases hk : k = 0
      · subst k
        exact (ObjectProperty.flat).prop_of_iso
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ _)).symm
          (ObjectProperty.prop_unit _)
      · exact (ObjectProperty.flat).prop_of_isZero
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (𝟙_ _) k hk)
    exact (exactFunctor _ _).prop_of_iso
      (SheafOfModules.siteSheafTensorRightIso R _).symm hf.2

private theorem tensor_system_good {W : Scheme.{t}} (P Q : Complex l E W)
    (hP : SystemGood l E P) (hQ : SystemGood l E Q) :
    SystemGood l E (total l E P Q) := by
  have h := SheafOfModules.KFlatTotalTensorModel.kFlat_total_tensor_model
    (coefficientSequenceCommRingSheaf l E W) P Q hP.1 hQ.1 hP.2 hQ.2
  exact ⟨h.1, h.2.1⟩

private theorem pull_system_good {V W : Scheme.{t}} (g : V ⟶ W)
    (P : Complex l E W) (hP : SystemGood l E P) :
    SystemGood l E (pull l E g P) := by
  obtain ⟨A, TA, _⟩ := ringedDerived_closed_symmetric_monoidal.{t + 1, t, u,
    (max u (t + 1)) + 1} (coefficientSequenceTopology (Scheme.ProEt.topology W))
      (coefficientSequenceCommRingSheaf l E W)
  obtain ⟨B, TB, _⟩ := ringedDerived_closed_symmetric_monoidal.{t + 1, t, u,
    (max u (t + 1)) + 1} (coefficientSequenceTopology (Scheme.ProEt.topology V))
      (coefficientSequenceCommRingSheaf l E V)
  obtain ⟨K, hK, _⟩ := AmbientPullbackTensor.tensorData_existsUnique l E g none A B TA TB
  exact hK.2.2.2 P hP

private theorem generator_models (W : Scheme.{t})
    (P : CochainComplex (scalarReductionSource l E W) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients
      (R := completedIntegralCommRingSheafUnrestricted l E W) P)
    (hf : ∀ k : ℤ, SheafOfModules.IsFlatOnSite
      (J := Scheme.ProEt.topology W)
      (R := completedIntegralCommRingSheafUnrestricted l E W) (P.X k)) :
    ∃ (N : Complex l E W)
      (κ : ∀ n : ℕ, level l E N n ≅
        ((scalarReductionExtension l E W n).mapHomologicalComplex (.up ℤ)).obj P),
      ∀ {m n : ℕ} (hmn : n ≤ m),
        transition l E N hmn ≫
            ((normalizedDVRModuleRes l E W hmn).mapHomologicalComplex (.up ℤ)).map
              (κ n).hom =
          (κ m).hom ≫ (NatTrans.mapHomologicalComplex
            (coefficientOrdinaryQuotient l E W hmn) (.up ℤ)).app P := by
  obtain ⟨S, _⟩ := coefficientDerivedSystemEvaluationCalculus l E W
  obtain ⟨N, _, κ, _, hκ⟩ := S.reductionModel P hP hf
  exact ⟨N, κ, fun h ↦ hκ _ _ h⟩

private theorem horizontal_identity {W : Scheme.{t}}
    (M : coefficientSequenceModules l E W) (n : ℕ) (U : W.ProEt)
    (x : M.val.obj (op (n, U))) :
    horizontal l E M (Nat.le_refl n) U x = x := by
  change M.val.presheaf.map (𝟙 (op (n, U))) x = x
  rw [M.val.presheaf.map_id]
  rfl

private theorem horizontal_compose {W : Scheme.{t}}
    (M : coefficientSequenceModules l E W) {a m n : ℕ}
    (ham : m ≤ a) (hmn : n ≤ m) (U : W.ProEt)
    (x : M.val.obj (op (a, U))) :
    horizontal l E M (le_trans hmn ham) U x =
      horizontal l E M hmn U (horizontal l E M ham U x) := by
  unfold horizontal
  have he : (Prod.mkHom (homOfLE (le_trans hmn ham)) (𝟙 U)).op =
      (Prod.mkHom (homOfLE ham) (𝟙 U)).op ≫
        (Prod.mkHom (homOfLE hmn) (𝟙 U)).op := by
    apply Quiver.Hom.unop_inj
    apply Prod.hom_ext
    · exact Subsingleton.elim _ _
    · simp
  rw [he, M.val.presheaf.map_comp]
  rfl

private theorem lifted_transformation_fac
    {C D T : Type*} [Category* C] [Category* D] [Category* T]
    (L : C ⥤ D) (S : MorphismProperty C) [L.IsLocalization S]
    (F G : C ⥤ T) (FD GD : D ⥤ T)
    [Localization.Lifting L S F FD] [Localization.Lifting L S G GD]
    (τ : F ⟶ G) (M : C) :
    (Localization.liftNatTrans L S F G FD GD τ).app (L.obj M) ≫
        (Localization.Lifting.iso L S G GD).hom.app M =
      (Localization.Lifting.iso L S F FD).hom.app M ≫ τ.app M := by
  rw [Localization.liftNatTrans_app]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

private theorem derived_evaluation_model {W : Scheme.{t}} (K : Complex l E W) :
    ∀ n : ℕ, ∃ e : (coefficientSequenceDerivedEvaluation l E W n).obj
              (DerivedCategory.Q.obj K) ≅
            DerivedCategory.Q.obj (level l E K n),
          e.hom = (coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.hom.app
            K := by
  intro n
  exact ⟨(coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.app
    K, rfl⟩

private theorem derived_restriction_model {W : Scheme.{t}} (K : Complex l E W) :
    ∃ e : (coefficientSequenceDerivedRestriction l E W).obj
              (DerivedCategory.Q.obj K) ≅
            DerivedCategory.Q.obj (completedTower l E K),
          e.hom = (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.hom.app
            K := by
  exact ⟨(coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.app
    K, rfl⟩

private theorem completed_evaluation_model {W : Scheme.{t}} (K : Complex l E W) :
    ∀ n : ℕ, ∃ e : (coefficientConstantTowerEvaluation l E W n).obj
              (DerivedCategory.Q.obj (completedTower l E K)) ≅
            (coefficientFiniteDerivedRestriction l E W n).obj
              (DerivedCategory.Q.obj (level l E K n)),
          e.hom = (completedTowerLevelIso l E K n).hom := by
  intro n
  exact ⟨completedTowerLevelIso l E K n, rfl⟩

private theorem completed_horizontal_model {W : Scheme.{t}} (K : Complex l E W) :
    ∀ (k : ℤ) {m n : ℕ} (hmn : n ≤ m) (U : W.ProEtᵒᵖ),
          HEq (fun x ↦
            (((((completedTower l E K).X k).map
              (homOfLE hmn).op).val.app U) x))
            (fun x : (K.X k).val.obj (op (m, U.unop)) ↦
              horizontal l E (K.X k) hmn U.unop x) := by
  intro k m n hmn U
  exact completedHorizontal l E (K.X k) m n hmn U

private theorem completed_localization_model {W : Scheme.{t}} (K : Complex l E W) :
    ∀ {m n : ℕ} (hmn : n ≤ m),
          (completedTowerDerivedTransition l E W hmn).app
                (DerivedCategory.Q.obj (completedTower l E K)) ≫
              (coefficientConstantTowerEvaluationFactors l E W n).hom.app
                (completedTower l E K) =
            (coefficientConstantTowerEvaluationFactors l E W m).hom.app
                (completedTower l E K) ≫
              DerivedCategory.Q.map
                ((NatTrans.mapHomologicalComplex
                  ((evaluation ℕᵒᵖ (scalarReductionSource l E W)).map (homOfLE hmn).op)
                    (.up ℤ)).app (completedTower l E K)) := by
  intro m n hmn
  let : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ℕᵒᵖ ⥤ scalarReductionSource l E W) (.up ℤ))
      (((evaluation ℕᵒᵖ (scalarReductionSource l E W)).obj (op m)).mapHomologicalComplex
        (.up ℤ) ⋙ DerivedCategory.Q) (coefficientConstantTowerEvaluation l E W m) :=
    ⟨coefficientConstantTowerEvaluationFactors l E W m⟩
  let : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ℕᵒᵖ ⥤ scalarReductionSource l E W) (.up ℤ))
      (((evaluation ℕᵒᵖ (scalarReductionSource l E W)).obj (op n)).mapHomologicalComplex
        (.up ℤ) ⋙ DerivedCategory.Q) (coefficientConstantTowerEvaluation l E W n) :=
    ⟨coefficientConstantTowerEvaluationFactors l E W n⟩
  exact lifted_transformation_fac DerivedCategory.Q
    (HomologicalComplex.quasiIso (ℕᵒᵖ ⥤ scalarReductionSource l E W) (.up ℤ)) _ _
    (coefficientConstantTowerEvaluation l E W m) (coefficientConstantTowerEvaluation l E W n)
    (Functor.whiskerRight (NatTrans.mapHomologicalComplex
      ((evaluation ℕᵒᵖ (scalarReductionSource l E W)).map (homOfLE hmn).op) (.up ℤ))
        DerivedCategory.Q) (completedTower l E K)

private theorem system_comparisons {W : Scheme.{t}} (K : Complex l E W)
    (hK : SystemGood l E K) :
        SystemGood l E K ∧
        (∀ n : ℕ, Good l E K n) ∧
        (∀ (k : ℤ) (U : W.ProEt) (n : ℕ)
          (x : (K.X k).val.obj (op (n, U))),
          horizontal l E (K.X k) (Nat.le_refl n) U x = x) ∧
        (∀ (k : ℤ) (U : W.ProEt) {a m n : ℕ} (ham : m ≤ a) (hmn : n ≤ m)
          (x : (K.X k).val.obj (op (a, U))),
          horizontal l E (K.X k) (le_trans hmn ham) U x =
            horizontal l E (K.X k) hmn U
              (horizontal l E (K.X k) ham U x)) ∧
        (∀ n : ℕ, ∃ e : (coefficientSequenceDerivedEvaluation l E W n).obj
              (DerivedCategory.Q.obj K) ≅
            DerivedCategory.Q.obj (level l E K n),
          e.hom = (coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.hom.app
            K) ∧
        (∃ e : (coefficientSequenceDerivedRestriction l E W).obj
              (DerivedCategory.Q.obj K) ≅
            DerivedCategory.Q.obj (completedTower l E K),
          e.hom = (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.hom.app
            K) ∧
        (∀ n : ℕ, ∃ e : (coefficientConstantTowerEvaluation l E W n).obj
              (DerivedCategory.Q.obj (completedTower l E K)) ≅
            (coefficientFiniteDerivedRestriction l E W n).obj
              (DerivedCategory.Q.obj (level l E K n)),
          e.hom = (completedTowerLevelIso l E K n).hom) ∧
        (∀ (k : ℤ) {m n : ℕ} (hmn : n ≤ m) (U : W.ProEtᵒᵖ),
          HEq (fun x ↦
            (((((completedTower l E K).X k).map
              (homOfLE hmn).op).val.app U) x))
            (fun x : (K.X k).val.obj (op (m, U.unop)) ↦
              horizontal l E (K.X k) hmn U.unop x)) ∧
        (∀ {m n : ℕ} (hmn : n ≤ m),
          (completedTowerDerivedTransition l E W hmn).app
                (DerivedCategory.Q.obj (completedTower l E K)) ≫
              (coefficientConstantTowerEvaluationFactors l E W n).hom.app
                (completedTower l E K) =
            (coefficientConstantTowerEvaluationFactors l E W m).hom.app
                (completedTower l E K) ≫
              DerivedCategory.Q.map
                ((NatTrans.mapHomologicalComplex
                  ((evaluation ℕᵒᵖ (scalarReductionSource l E W)).map (homOfLE hmn).op)
                    (.up ℤ)).app (completedTower l E K))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hK
  · exact (system_good_iff l E _).1 (hK)
  · intro k U n x
    exact horizontal_identity l E _ n U x
  · intro k U a m n ham hmn x
    exact horizontal_compose l E _ ham hmn U x
  · exact derived_evaluation_model l E K
  · exact derived_restriction_model l E K
  · exact completed_evaluation_model l E K
  · exact completed_horizontal_model l E K
  · exact completed_localization_model l E K

/-- The strict-system construction together with all expression-level comparison data: the
strict towers `N` of ordinary reductions with their identifications `κ`, and for every
prescribed expression its level and system comparisons. -/
theorem quotientExpressionStrictKFlatTowers_towerData
    {Z X Y : Scheme.{t}} (h : Z ⟶ X) (f : X ⟶ Y)
    (_hlZ : ∀ x : Z, IsUnit (l : Z.residueField x))
    (_hlX : ∀ x : X, IsUnit (l : X.residueField x))
    (_hlY : ∀ x : Y, IsUnit (l : Y.residueField x))
    (r : ℕ) (P : Fin r → CochainComplex (scalarReductionSource l E Y) ℤ)
    (hP : ∀ i : Fin r, CochainComplex.IsKFlatIndependentCoefficients
      (R := completedIntegralCommRingSheafUnrestricted l E Y) (P i))
    (_hflat : ∀ (i : Fin r) (k : ℤ), SheafOfModules.IsFlatOnSite
      (J := Scheme.ProEt.topology Y)
      (R := completedIntegralCommRingSheafUnrestricted l E Y) ((P i).X k)) :
    ∃ (N : Fin r → Complex l E Y)
      (κ : ∀ (i : Fin r) (n : ℕ), level l E (N i) n ≅
        ((scalarReductionExtension l E Y n).mapHomologicalComplex (.up ℤ)).obj (P i)),
      (∀ (i : Fin r) {m n : ℕ} (hmn : n ≤ m),
        transition l E (N i) hmn ≫
            ((normalizedDVRModuleRes l E Y hmn).mapHomologicalComplex (.up ℤ)).map
              (κ i n).hom =
          (κ i m).hom ≫
            (NatTrans.mapHomologicalComplex (coefficientOrdinaryQuotient l E Y hmn)
              (.up ℤ)).app (P i)) ∧
      (∀ (i : Fin r) (n : ℕ),
        ∃ e : (coefficientFiniteDerivedExtension l E Y n).obj
            (DerivedCategory.Q.obj (P i)) ≅ DerivedCategory.Q.obj (level l E (N i) n),
          e.hom = (coefficientFiniteReductionModel l E Y (P i) (hP i) n).hom ≫
            DerivedCategory.Q.map (κ i n).inv) ∧
      (∀ (W : Scheme.{t}) (A : Expression h f r W),
        SystemGood l E (A.interpret l E N) ∧
        (∀ n : ℕ, Good l E (A.interpret l E N) n) ∧
        (∀ (k : ℤ) (U : W.ProEt) (n : ℕ)
          (x : ((A.interpret l E N).X k).val.obj (op (n, U))),
          horizontal l E ((A.interpret l E N).X k) (Nat.le_refl n) U x = x) ∧
        (∀ (k : ℤ) (U : W.ProEt) {a m n : ℕ} (ham : m ≤ a) (hmn : n ≤ m)
          (x : ((A.interpret l E N).X k).val.obj (op (a, U))),
          horizontal l E ((A.interpret l E N).X k) (le_trans hmn ham) U x =
            horizontal l E ((A.interpret l E N).X k) hmn U
              (horizontal l E ((A.interpret l E N).X k) ham U x)) ∧
        (∀ n : ℕ, ∃ e : (coefficientSequenceDerivedEvaluation l E W n).obj
              (DerivedCategory.Q.obj (A.interpret l E N)) ≅
            DerivedCategory.Q.obj (level l E (A.interpret l E N) n),
          e.hom = (coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.hom.app
            (A.interpret l E N)) ∧
        (∃ e : (coefficientSequenceDerivedRestriction l E W).obj
              (DerivedCategory.Q.obj (A.interpret l E N)) ≅
            DerivedCategory.Q.obj (completedTower l E (A.interpret l E N)),
          e.hom = (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.hom.app
            (A.interpret l E N)) ∧
        (∀ n : ℕ, ∃ e : (coefficientConstantTowerEvaluation l E W n).obj
              (DerivedCategory.Q.obj (completedTower l E (A.interpret l E N))) ≅
            (coefficientFiniteDerivedRestriction l E W n).obj
              (DerivedCategory.Q.obj (level l E (A.interpret l E N) n)),
          e.hom = (completedTowerLevelIso l E (A.interpret l E N) n).hom) ∧
        (∀ (k : ℤ) {m n : ℕ} (hmn : n ≤ m) (U : W.ProEtᵒᵖ),
          HEq (fun x ↦
            (((((completedTower l E (A.interpret l E N)).X k).map
              (homOfLE hmn).op).val.app U) x))
            (fun x : ((A.interpret l E N).X k).val.obj (op (m, U.unop)) ↦
              horizontal l E ((A.interpret l E N).X k) hmn U.unop x)) ∧
        (∀ {m n : ℕ} (hmn : n ≤ m),
          (completedTowerDerivedTransition l E W hmn).app
                (DerivedCategory.Q.obj (completedTower l E (A.interpret l E N))) ≫
              (coefficientConstantTowerEvaluationFactors l E W n).hom.app
                (completedTower l E (A.interpret l E N)) =
            (coefficientConstantTowerEvaluationFactors l E W m).hom.app
                (completedTower l E (A.interpret l E N)) ≫
              DerivedCategory.Q.map
                ((NatTrans.mapHomologicalComplex
                  ((evaluation ℕᵒᵖ (scalarReductionSource l E W)).map (homOfLE hmn).op)
                    (.up ℤ)).app (completedTower l E (A.interpret l E N))))) ∧
      (∀ (W : Scheme.{t}) (A B : Expression h f r W),
        TensorTransitions l E (A.interpret l E N) (B.interpret l E N) ∧
        (∀ S : CoefficientDerivedSystemTensors l E W,
          ∃ (hA : SystemGood l E (A.interpret l E N))
            (hB : SystemGood l E (B.interpret l E N))
            (e : DerivedCategory.Q.obj
                (total (W := W) l E (A.interpret l E N) (B.interpret l E N)) ≅
              S.systemClosed.tensor.obj
                (DerivedCategory.Q.obj (A.interpret l E N),
                  DerivedCategory.Q.obj (B.interpret l E N))),
            e.hom = (CoefficientTensorModels.iso.{u, t+1, t}
              (coefficientSequenceTopology (Scheme.ProEt.topology W))
              (coefficientSequenceCommRingSheaf l E W) S.systemClosed S.systemTensorModel
              (A.interpret l E N) (B.interpret l E N) hA.1 hB.1).hom) ∧
        (∀ (n : ℕ) (S : CoefficientDerivedSystemTensors l E W),
          ∃ (hA : Good l E (A.interpret l E N) n)
            (hB : Good l E (B.interpret l E N) n)
            (e : DerivedCategory.Q.obj
                (level l E (total l E (A.interpret l E N) (B.interpret l E N)) n) ≅
              (S.finiteClosed n).tensor.obj
                (DerivedCategory.Q.obj (level l E (A.interpret l E N) n),
                  DerivedCategory.Q.obj (level l E (B.interpret l E N) n))),
            e.hom = (tensorComparison l E (A.interpret l E N) (B.interpret l E N)
              n S hA hB).hom)) ∧
      (∀ {V W : Scheme.{t}} (g : V ⟶ W), AllowedArrow h f g →
        ∀ A : Expression h f r W,
          PullbackTransitions l E g (A.interpret l E N) ∧
          (∀ n : ℕ, PullbackModel l E g (A.interpret l E N) n ∧
            PullbackComputes l E g (A.interpret l E N) n) ∧
          ∃ e : (integralComparisonDerivedSequencePullback l E g).obj
                (DerivedCategory.Q.obj (A.interpret l E N)) ≅
              DerivedCategory.Q.obj (pull l E g (A.interpret l E N)),
            e.hom = (integralComparisonSequencePullback l E g).mapDerivedCategoryFactors.hom.app
              (A.interpret l E N)) := by
  classical
  have hex (i : Fin r) := generator_models l E Y (P i) (hP i) (_hflat i)
  choose N κ hτ using hex
  have hN (i : Fin r) : SystemGood l E (N i) := by
    apply (system_good_iff l E _).2
    intro n
    constructor
    · exact SheafOfModules.kFlat_iso_independent
        (integralCoefficientCommRingSheaf l E Y n) (κ i n).symm
        ((coefficientTensorModelPreservation l E Y).1 (P i) (hP i) n)
    · intro k
      exact SheafOfModules.flatOnSite_of_iso
        (integralCoefficientCommRingSheaf l E Y n)
        ((HomologicalComplex.eval _ _ k).mapIso (κ i n).symm)
        (reduction_flat l E Y (P i) (hP i) (_hflat i) n k)
  have hA (W : Scheme.{t}) (A : Expression h f r W) :
      SystemGood l E (A.interpret l E N) := by
    induction A with
    | input i => exact hN i
    | unitY => exact unit_system_good l E Y
    | unitX => exact unit_system_good l E X
    | unitZ => exact unit_system_good l E Z
    | tensor A B hA hB => exact tensor_system_good l E _ _ hA hB
    | pullF A hA => exact pull_system_good l E f _ hA
    | pullH A hA => exact pull_system_good l E h _ hA
    | pullHF A hA => exact pull_system_good l E (h ≫ f) _ hA
  refine ⟨N, κ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i m n hmn
    exact hτ i hmn
  · intro i n
    exact ⟨coefficientFiniteReductionModel l E Y (P i) (hP i) n ≪≫
      DerivedCategory.Q.mapIso (κ i n).symm, rfl⟩
  · intro W A
    exact system_comparisons l E _ (hA W A)
  · intro W A B
    refine ⟨(strictTensorAdjointConstructor l E _ _).1, ?_, ?_⟩
    · intro S
      exact ⟨hA W A, hA W B, CoefficientTensorModels.iso.{u, t+1, t}
        (coefficientSequenceTopology (Scheme.ProEt.topology W))
        (coefficientSequenceCommRingSheaf l E W) S.systemClosed S.systemTensorModel
        (A.interpret l E N) (B.interpret l E N) (hA W A).1 (hA W B).1, rfl⟩
    · intro n S
      exact ⟨(system_good_iff l E _).1 (hA W A) n,
        (system_good_iff l E _).1 (hA W B) n, tensorComparison l E
          (A.interpret l E N) (B.interpret l E N) n S
          ((system_good_iff l E _).1 (hA W A) n)
          ((system_good_iff l E _).1 (hA W B) n), rfl⟩
  · intro V W g _hg A
    refine ⟨(strictPullbackAdjointConstructor l E g _).1,
      (strictPullbackAdjointConstructor l E g _).2.1, ?_⟩
    exact ⟨(integralComparisonSequencePullback l E g).mapDerivedCategoryFactors.app
        (A.interpret l E N), rfl⟩

/-- Every prescribed expression has its actual strict quotient maps, flat terms and
K-flatness both at each finite level and as a system. All comparisons use these
representatives, and the completed tower retains the actual arrows. -/
theorem quotientExpressionStrictKFlatTowers
    {Z X Y : Scheme.{t}} (h : Z ⟶ X) (f : X ⟶ Y)
    (_hlZ : ∀ x : Z, IsUnit (l : Z.residueField x))
    (_hlX : ∀ x : X, IsUnit (l : X.residueField x))
    (_hlY : ∀ x : Y, IsUnit (l : Y.residueField x))
    (r : ℕ) (P : Fin r → CochainComplex (scalarReductionSource l E Y) ℤ)
    (hP : ∀ i : Fin r, CochainComplex.IsKFlatIndependentCoefficients
      (R := completedIntegralCommRingSheafUnrestricted l E Y) (P i))
    (_hflat : ∀ (i : Fin r) (k : ℤ), SheafOfModules.IsFlatOnSite
      (J := Scheme.ProEt.topology Y)
      (R := completedIntegralCommRingSheafUnrestricted l E Y) ((P i).X k)) :
    (∀ {V W : Scheme.{t}} (g : V ⟶ W), AllowedArrow h f g →
      (∀ n : ℕ, IsIso (constantCoefficientMap l E g n) ∧
        PreservesFiniteLimits (integralOperationsLevelPullback l E g n) ∧
        PreservesFiniteColimits (integralOperationsLevelPullback l E g n)) ∧
      (∀ {m n : ℕ} (hmn : n ≤ m),
        (coefficientInverseImage.{t, u} g).map
            ((coefficientToModel.{t, u} W).map (coefficientFiniteQuotient l E W hmn)) ≫
            constantCoefficientMap l E g n =
          constantCoefficientMap l E g m ≫
            (coefficientToModel.{t, u} V).map (coefficientFiniteQuotient l E V hmn))) ∧
    (∀ (W : Scheme.{t}) {m n : ℕ} (hmn : n ≤ m) (U : W.ProEt)
      (b : (integralCoefficientCommRingSheaf l E W m).obj.obj (op U)),
      horizontal l E ((𝟙_ (Complex l E W)).X 0) hmn U (unitSection l E W m U b) =
        unitSection l E W n U ((coefficientFiniteQuotient l E W hmn).hom.app (op U) b)) ∧
    ∃ (N : Fin r → Complex l E Y)
      (κ : ∀ (i : Fin r) (n : ℕ), level l E (N i) n ≅
        ((scalarReductionExtension l E Y n).mapHomologicalComplex (.up ℤ)).obj (P i)),
      (∀ (i : Fin r) {m n : ℕ} (hmn : n ≤ m),
        transition l E (N i) hmn ≫
            ((normalizedDVRModuleRes l E Y hmn).mapHomologicalComplex (.up ℤ)).map
              (κ i n).hom =
          (κ i m).hom ≫
            (NatTrans.mapHomologicalComplex (coefficientOrdinaryQuotient l E Y hmn)
              (.up ℤ)).app (P i)) ∧
      (∀ (i : Fin r) (n : ℕ),
        ∃ e : (coefficientFiniteDerivedExtension l E Y n).obj
            (DerivedCategory.Q.obj (P i)) ≅ DerivedCategory.Q.obj (level l E (N i) n),
          e.hom = (coefficientFiniteReductionModel l E Y (P i) (hP i) n).hom ≫
            DerivedCategory.Q.map (κ i n).inv) ∧
      (∀ (W : Scheme.{t}) (A : Expression h f r W),
        SystemGood l E (A.interpret l E N) ∧
        (∀ n : ℕ, Good l E (A.interpret l E N) n) ∧
        (∀ (k : ℤ) (U : W.ProEt) (n : ℕ)
          (x : ((A.interpret l E N).X k).val.obj (op (n, U))),
          horizontal l E ((A.interpret l E N).X k) (Nat.le_refl n) U x = x) ∧
        (∀ (k : ℤ) (U : W.ProEt) {a m n : ℕ} (ham : m ≤ a) (hmn : n ≤ m)
          (x : ((A.interpret l E N).X k).val.obj (op (a, U))),
          horizontal l E ((A.interpret l E N).X k) (le_trans hmn ham) U x =
            horizontal l E ((A.interpret l E N).X k) hmn U
              (horizontal l E ((A.interpret l E N).X k) ham U x)) ∧
        (∀ n : ℕ, ∃ e : (coefficientSequenceDerivedEvaluation l E W n).obj
              (DerivedCategory.Q.obj (A.interpret l E N)) ≅
            DerivedCategory.Q.obj (level l E (A.interpret l E N) n),
          e.hom = (coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.hom.app
            (A.interpret l E N)) ∧
        (∃ e : (coefficientSequenceDerivedRestriction l E W).obj
              (DerivedCategory.Q.obj (A.interpret l E N)) ≅
            DerivedCategory.Q.obj (completedTower l E (A.interpret l E N)),
          e.hom = (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.hom.app
            (A.interpret l E N)) ∧
        (∀ n : ℕ, ∃ e : (coefficientConstantTowerEvaluation l E W n).obj
              (DerivedCategory.Q.obj (completedTower l E (A.interpret l E N))) ≅
            (coefficientFiniteDerivedRestriction l E W n).obj
              (DerivedCategory.Q.obj (level l E (A.interpret l E N) n)),
          e.hom = (completedTowerLevelIso l E (A.interpret l E N) n).hom) ∧
        (∀ (k : ℤ) {m n : ℕ} (hmn : n ≤ m) (U : W.ProEtᵒᵖ),
          HEq (fun x ↦
            (((((completedTower l E (A.interpret l E N)).X k).map
              (homOfLE hmn).op).val.app U) x))
            (fun x : ((A.interpret l E N).X k).val.obj (op (m, U.unop)) ↦
              horizontal l E ((A.interpret l E N).X k) hmn U.unop x)) ∧
        (∀ {m n : ℕ} (hmn : n ≤ m),
          (completedTowerDerivedTransition l E W hmn).app
                (DerivedCategory.Q.obj (completedTower l E (A.interpret l E N))) ≫
              (coefficientConstantTowerEvaluationFactors l E W n).hom.app
                (completedTower l E (A.interpret l E N)) =
            (coefficientConstantTowerEvaluationFactors l E W m).hom.app
                (completedTower l E (A.interpret l E N)) ≫
              DerivedCategory.Q.map
                ((NatTrans.mapHomologicalComplex
                  ((evaluation ℕᵒᵖ (scalarReductionSource l E W)).map (homOfLE hmn).op)
                    (.up ℤ)).app (completedTower l E (A.interpret l E N))))) ∧
      (∀ (W : Scheme.{t}) (A B : Expression h f r W),
        TensorTransitions l E (A.interpret l E N) (B.interpret l E N) ∧
        (∀ S : CoefficientDerivedSystemTensors l E W,
          ∃ (hA : SystemGood l E (A.interpret l E N))
            (hB : SystemGood l E (B.interpret l E N))
            (e : DerivedCategory.Q.obj
                (total (W := W) l E (A.interpret l E N) (B.interpret l E N)) ≅
              S.systemClosed.tensor.obj
                (DerivedCategory.Q.obj (A.interpret l E N),
                  DerivedCategory.Q.obj (B.interpret l E N))),
            e.hom = (CoefficientTensorModels.iso.{u, t+1, t}
              (coefficientSequenceTopology (Scheme.ProEt.topology W))
              (coefficientSequenceCommRingSheaf l E W) S.systemClosed S.systemTensorModel
              (A.interpret l E N) (B.interpret l E N) hA.1 hB.1).hom) ∧
        (∀ (n : ℕ) (S : CoefficientDerivedSystemTensors l E W),
          ∃ (hA : Good l E (A.interpret l E N) n)
            (hB : Good l E (B.interpret l E N) n)
            (e : DerivedCategory.Q.obj
                (level l E (total l E (A.interpret l E N) (B.interpret l E N)) n) ≅
              (S.finiteClosed n).tensor.obj
                (DerivedCategory.Q.obj (level l E (A.interpret l E N) n),
                  DerivedCategory.Q.obj (level l E (B.interpret l E N) n))),
            e.hom = (tensorComparison l E (A.interpret l E N) (B.interpret l E N)
              n S hA hB).hom)) ∧
      (∀ {V W : Scheme.{t}} (g : V ⟶ W), AllowedArrow h f g →
        ∀ A : Expression h f r W,
          PullbackTransitions l E g (A.interpret l E N) ∧
          (∀ n : ℕ, PullbackModel l E g (A.interpret l E N) n ∧
            PullbackComputes l E g (A.interpret l E N) n) ∧
          ∃ e : (integralComparisonDerivedSequencePullback l E g).obj
                (DerivedCategory.Q.obj (A.interpret l E N)) ≅
              DerivedCategory.Q.obj (pull l E g (A.interpret l E N)),
            e.hom = (integralComparisonSequencePullback l E g).mapDerivedCategoryFactors.hom.app
              (A.interpret l E N)) := by
  exact ⟨quotientExpressionStrictKFlatTowers_constantMaps l E h f _hlZ _hlX _hlY r P hP _hflat,
    quotientExpressionStrictKFlatTowers_unitTransitions l E h f _hlZ _hlX _hlY r P hP _hflat,
    quotientExpressionStrictKFlatTowers_towerData l E h f _hlZ _hlX _hlY r P hP _hflat⟩

end WeilConjectures.StrictQuotient
