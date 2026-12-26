/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.DerivedCompleteModuleComplex
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.Triangulated.DerivedLimit

/-! # PointFgCompleteComplexes
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

/-- The full-subcategory predicate: cohomology has finite support and the specified
finiteness property, and the object is derived complete for I. -/
noncomputable def pointFgComplete (R : Type u) [CommRing R] (I : Ideal R) :
    ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
  fun K ↦ (∃ s : Finset ℤ, ∀ i : ℤ, i ∉ s →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K)) ∧
    (∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K)) ∧
    DerivedCategory.IsDerivedComplete I K

end DerivedCategory
