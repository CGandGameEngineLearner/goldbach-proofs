/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Canonical.CanonicalCompactSupportSiteComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sf.SfIntrinsicRealizationTransport
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Iso
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Open.OpenImmersionSquare
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Extension.ProEtaleExtensionZero
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.BaseChangeSquare
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.MorphismDefs
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.BaseChange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.Refinement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ExactUnboundedExchange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStar
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.BaseChange.Square
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleLowerShriekBaseChangeMap
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedCategories
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModulesSupplement
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantRingOperations
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Extension.ProEtaleExtensionZero
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Compact.CompactSupportProperFactor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Compact.CompactSupportOpenFactor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Open.OpenSiteEvaluationCounit
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleSiteComparisonSupplement
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtaleDerivedCategory
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedCategories
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Coefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.RingedSiteModules
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleInverseImageModulesExact
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Compactification.RefinementCategory

/-! # Compactified site comparison and open restriction

The comparison is obtained by canonical mate pasting. The coefficient category is the canonical
fixed-scalar presentation of ordinary constant-ring modules. All operations are ordinary and are
restricted to D+.

## Main definitions and statements

- `compactSupportEtaleExchangePlus`, `compactSupportProEtaleExchangePlus`: the two actual
  proper-exchange followed by inverse open-extension-exchange maps.
- `compactSupportSiteComparison_open`: their compatibility with the canonical comparison.
- `compactSupportSiteComparison_open_counits`: the direct-image and evaluation normalizations.

## References

* Stacks Project, Tags 09A6, 09AF
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.ProEtale

/-- The site factors used in J preserve the actual proper and open-evaluation counits.
The same assertion for the restricted compactification is obtained by applying this
statement to c.ofIsPullback sq. -/
theorem compactSupportSiteComparison_open_counits
    (A : Type (u + 1)) [CommRing A] [Finite A]
    {X S : Scheme.{u}} [IsNoetherian X] [IsNoetherian S]
    {f : X ⟶ S} (c : Compactification f) [IsNoetherian c.Z] :
    (∀ K : DerivedCategory.Plus (Sheaf c.Z.smallEtaleTopology (ModuleCat.{u + 1} A)),
      (fixedComparisonPullbackPlus A c.g).hom.app
          ((Etale.rightDerivedLowerStarPlus (ModuleCat.{u + 1} A) c.g).obj K) ≫
        (upperStar (ModuleCat.{u + 1} A) c.g).mapDerivedCategoryPlus.map
          ((fixedComparisonDirectImageMatePlus A c.g).app K) ≫
        (derivedUpperStarLowerStarAdjunctionPlus (ModuleCat.{u + 1} A) c.g).counit.app
          ((comparisonUpperStar (ModuleCat.{u + 1} A) c.Z).mapDerivedCategoryPlus.obj K) =
      (comparisonUpperStar (ModuleCat.{u + 1} A) c.Z).mapDerivedCategoryPlus.map
        ((Etale.derivedUpperStarLowerStarAdjunctionPlus (ModuleCat.{u + 1} A) c.g).counit.app K)) ∧
    (∀ B : DerivedCategory.Plus (Sheaf c.Z.smallEtaleTopology (ModuleCat.{u + 1} A)),
      (comparisonUpperStar (ModuleCat.{u + 1} A) c.Z).mapDerivedCategoryPlus.map
          ((Etale.openImmersionLowerShriekUpperStarAdjunction
            (ModuleCat.{u + 1} A) c.i).mapDerivedCategoryPlusAdjunction.counit.app B) =
        (properOpenSiteExtensionIso A c.i).hom.app
          ((Etale.upperStar (ModuleCat.{u + 1} A) c.i).mapDerivedCategoryPlus.obj B) ≫
        (openImmersionLowerShriek (ModuleCat.{u + 1} A) c.i).mapDerivedCategoryPlus.map
          ((fixedComparisonPullbackPlus A c.i).hom.app B) ≫
        (openImmersionLowerShriekUpperStarAdjunction
          (ModuleCat.{u + 1} A) c.i).mapDerivedCategoryPlusAdjunction.counit.app
            ((comparisonUpperStar (ModuleCat.{u + 1} A) c.Z).mapDerivedCategoryPlus.obj B)) := by
  constructor
  · intro K
    exact fixedComparisonDirectImageMatePlus_counit A c.g K
  · exact openSiteEvaluationCounit A c.i

end AlgebraicGeometry.ProEtale
