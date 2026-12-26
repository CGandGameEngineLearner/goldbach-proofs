/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ChosenCartesianSquare
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedCategories
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.OpenImmersionLowerShriekBaseChange
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UpperLowerStarCoherence
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.Comp
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedExactSquare
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.BaseChange.Pasting

/-!
# Derived extension-by-zero base change

## Implementation details

* The `IsPullback` argument of `extensionZeroBaseChangeDerivedPlusIso` is the property
  underlying `OpenImmersionSquare`; its chosen pullback identification does not affect the
  canonical map.

## References

* Stacks Project, Tags 03S6, 0F70 and 015F
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

section DerivedTools

open CategoryTheory.Limits

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

end DerivedTools

section Underived

variable (A : Type*) [Category.{u + 1} A] [Abelian A]
  [IsGrothendieckAbelian.{u + 1} A] [HasSmallSiteSheafify A]

end Underived

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The inverse of the canonical adjunction mate, applied termwise and localized,
restricted to bounded below derived categories. -/
noncomputable def extensionZeroBaseChangeDerivedPlusIso
    {U' U X' X : Scheme.{u}} {gU : U' ⟶ U} {j' : U' ⟶ X'}
    {j : U ⟶ X} {g : X' ⟶ X} [IsOpenImmersion j] [IsOpenImmersion j']
    (sq : IsPullback gU j' j g) :
    ((j)_!open[ModuleCat.{u + 1} Λ]).mapDerivedCategoryPlus ⋙
        ((g)^*[ModuleCat.{u + 1} Λ]).mapDerivedCategoryPlus ≅
      ((gU)^*[ModuleCat.{u + 1} Λ]).mapDerivedCategoryPlus ⋙
        ((j')_!open[ModuleCat.{u + 1} Λ]).mapDerivedCategoryPlus :=
  (Functor.mapDerivedCategoryPlusCompIso _ _).symm ≪≫
    Functor.mapDerivedCategoryPlusNatIso
      (@asIso _ _ _ _ _ (isIso_openImmersionLowerShriekBaseChangeMap
        (ModuleCat.{u + 1} Λ) sq)).symm ≪≫
    Functor.mapDerivedCategoryPlusCompIso _ _

end AlgebraicGeometry.Etale
