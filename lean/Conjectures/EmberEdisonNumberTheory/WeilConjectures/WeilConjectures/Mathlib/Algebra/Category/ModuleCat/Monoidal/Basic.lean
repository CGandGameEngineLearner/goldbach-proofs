/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The unit module under restriction of scalars

For a ring morphism `R →+* S`, the `R`-module underlying the unit `S`-module `𝟙_ (ModuleCat S)`
is `S`: for the quotient map `R →+* R ⧸ J` (`ModuleCat.restrictScalarsQuotientMkUnitIso`) and for
the algebra map of an `R`-algebra (`ModuleCat.restrictScalarsAlgebraMapUnitLinearEquiv`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The `R`-module underlying the unit `R ⧸ J`-module is `R ⧸ J`. -/
noncomputable def restrictScalarsQuotientMkUnitIso (J : Ideal R) :
    (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk J)).obj (𝟙_ (ModuleCat.{u} (R ⧸ J))) ≅
      ModuleCat.of R (R ⧸ J) :=
  LinearEquiv.toModuleIso (X₁ := (ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk J)).obj
      (𝟙_ (ModuleCat.{u} (R ⧸ J)))) (X₂ := R ⧸ J)
    { toFun := id
      invFun := id
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }

/-- For an `R`-algebra `S`, the `R`-module underlying the unit `S`-module is `S`. -/
noncomputable def restrictScalarsAlgebraMapUnitLinearEquiv (S : Type u) [CommRing S]
    [Algebra R S] :
    S ≃ₗ[R] (ModuleCat.restrictScalars.{u} (algebraMap R S)).obj (𝟙_ (ModuleCat.{u} S)) where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' r x := Algebra.smul_def r x
  left_inv _ := rfl
  right_inv _ := rfl

end ModuleCat
