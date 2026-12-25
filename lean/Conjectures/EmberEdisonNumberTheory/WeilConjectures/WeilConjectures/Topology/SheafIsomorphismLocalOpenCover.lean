/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedHomMayerVietoris
import Mathlib.CategoryTheory.Sites.LocalProperties

/-!
# Isomorphisms of sheaf modules are local on an open cover

A morphism of sheaves of modules on a ringed space is an isomorphism if and only if its
restrictions to the members of an open cover are isomorphisms.

## References

* [Stacks Project, Tag 04TN](https://stacks.math.columbia.edu/tag/04TN)
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u₂ v₂ w₂

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry

/-- A morphism of modules on a ringed space is an isomorphism exactly when its
restriction to every member of an open cover is an isomorphism. -/
theorem sheaf_module_isIso_iff_isIso_over_open_cover
    (X : RingedSpace.{u₂}) (I : Type w₂) (U : I → Opens X)
    (hcover : ⨆ i, U i = ⊤)
    (M N : SheafOfModules.{max u₂ v₂} (moduleRings X))
    (α : M ⟶ N) :
    IsIso α ↔ ∀ i : I, IsIso (α.over (U i)) := by
  constructor
  · intro h i
    exact (SheafOfModules.overFunctor (moduleRings X) (U i)).map_isIso α
  · intro h
    have : IsIso ((SheafOfModules.toSheaf (moduleRings X)).map α) := by
      apply Sheaf.isIso_of_coversTop ((Opens.coversTop_iff X U).2 hcover)
      intro i
      have := h i
      change IsIso ((SheafOfModules.toSheaf ((moduleRings X).over (U i))).map
        (α.over (U i)))
      infer_instance
    exact isIso_of_reflects_iso α (SheafOfModules.toSheaf (moduleRings X))

end AlgebraicGeometry
