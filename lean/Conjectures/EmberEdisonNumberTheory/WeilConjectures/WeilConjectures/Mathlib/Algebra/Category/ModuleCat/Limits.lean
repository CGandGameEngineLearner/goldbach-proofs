/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# The forgetful functor from modules to abelian groups is exact

It preserves finite limits and finite colimits.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe v u

open CategoryTheory Limits

namespace ModuleCat

variable (R : Type u) [Ring R]

/-- The forgetful functor from `R`-modules to abelian groups preserves finite limits. -/
instance forget₂AddCommGroup_preservesFiniteLimits :
    PreservesFiniteLimits (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) where
  preservesFiniteLimits _ := ⟨fun {_} ↦ inferInstance⟩

/-- The forgetful functor from `R`-modules to abelian groups preserves finite colimits. -/
instance forget₂AddCommGroup_preservesFiniteColimits :
    PreservesFiniteColimits (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) where
  preservesFiniteColimits _ := ⟨fun {_} ↦ inferInstance⟩

end ModuleCat
