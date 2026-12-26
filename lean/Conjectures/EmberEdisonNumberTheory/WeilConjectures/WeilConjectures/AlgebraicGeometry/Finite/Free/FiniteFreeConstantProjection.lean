/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedCategories
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Coefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerStarProjection
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.FlatModuleCat
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.Defs
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.CategoryTheory.Sites.ConstantSheafOver
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.ProjectionFormula
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Perfect.SitePerfect

/-!
# Projection for bounded finite free constant complexes

## Implementation details

The finite free case is proved through dualizability of bounded finite free complexes.

## References

* Stacks Project, Tag 0944
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace AlgebraicGeometry.Etale

attribute [local instance] Sheaf.monoidalCategory

/-- The projection map is invertible on a bounded finite free constant complex. -/
theorem isIso_projectionMap_bounded_finiteFree_constant
    (A : Type (u + 1)) [CommRing A] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)))
    (P : CochainComplex (ModuleCat.{u + 1} A) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hP : ∀ i : ℤ, ∃ n : ℕ,
      Nonempty (P.X i ≅ ModuleCat.of A (Fin n → A))) :
    IsIso (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} A) f).app K).app
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)).mapDerivedCategory.obj
        (DerivedCategory.Q.obj P))) := by
  let C := constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)
  let QP := (C.mapHomologicalComplex (.up ℤ)).obj P
  have hQP (i : ℤ) : IsDualizableSheaf (QP.X i) := by
    obtain ⟨n, ⟨e⟩⟩ := hP i
    exact IsDualizableSheaf.of_iso (C.mapIso e).symm
      (isDualizableSheaf_constantSheaf_pi n)
  have hD := DerivedCategory.isDualizableEtale_Q_obj QP a b hQP
  have hD' := hD.of_iso (C.mapDerivedCategoryFactors.app P).symm
  have result := isIso_rightDerivedLowerStarProjectionMap_app_app_of_isDualizable
    (L := C.mapDerivedCategory.obj (DerivedCategory.Q.obj P))
    (ModuleCat.{u + 1} A) f K hD'
  exact result

end AlgebraicGeometry.Etale
