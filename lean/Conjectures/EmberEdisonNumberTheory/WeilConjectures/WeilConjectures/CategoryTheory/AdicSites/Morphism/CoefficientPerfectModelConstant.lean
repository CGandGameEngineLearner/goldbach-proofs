/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.CommutativeSiteDerivedConstantModuleFunctor
import all Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.AdicCoefficientFiltration

/-!
# Constant modules of the coefficient ring and its quotients

Source: Stacks Project, Tag 093J.

The constant sheaf functor `ModuleCat A ⥤ T.modules A` sends `A` to the unit module and
`A/I^(n+1)` to the constant quotient module `T.quotientModule A I n`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.AdicSites

/-- The exact constant module functor of a small site. -/
abbrev Site.constantModule (T : Site.{u}) (A : Type u) [CommRing A] :
    ModuleCat.{u} A ⥤ T.modules A :=
  commutativeSiteConstantModuleFunctor T.topology A

/-- The constant module of `A` is the unit module. -/
def Site.constantModuleUnitIso (T : Site.{u}) (A : Type u) [CommRing A] :
    (T.constantModule A).obj (ModuleCat.of A A) ≅
      SheafOfModules.unit (siteModuleRings (T.ring A)) :=
  AlgebraicGeometry.Scheme.constantUnitIso T.topology A

/-- The `A`-module `A/I^(n+1)` is the restriction of scalars of the quotient ring. -/
def quotientRestrictScalarsIso {A : Type u} [CommRing A] (I : Ideal A) (n : ℕ) :
    ModuleCat.of A (A ⧸ I ^ (n + 1)) ≅
      (ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ (n + 1)))).obj
        (ModuleCat.of (A ⧸ I ^ (n + 1)) (A ⧸ I ^ (n + 1))) :=
  LinearEquiv.toModuleIso
    { toFun := id
      invFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ by
        rw [Algebra.smul_def]
        rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The constant module of `A/I^(n+1)` is the constant quotient module. -/
def Site.constantModuleQuotientIso (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A)
    (n : ℕ) :
    (T.constantModule A).obj (ModuleCat.of A (A ⧸ I ^ (n + 1))) ≅
      (ConstantCompletion.res (ConstantCompletion.quotient T.topology A I n)).obj
        (SheafOfModules.unit _) :=
  (T.constantModule A).mapIso (quotientRestrictScalarsIso I n) ≪≫
    @asIso _ _ _ _ (AlgebraicGeometry.Scheme.constantScalarComparison T.topology
      (Ideal.Quotient.mk (I ^ (n + 1))))
      (AlgebraicGeometry.Scheme.constantScalarComparison_isIso T.topology _)

end CategoryTheory.AdicSites
