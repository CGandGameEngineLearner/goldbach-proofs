/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.BoundedConstructibleComplexes
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ConstructibleEtaleModuleSheafComparisonExtension
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ConstructibleModuleSubobjectNoetherian

/-!
# Subsheaves of constructible module sheaves on Noetherian schemes

## References

* Stacks Project, Tag 03RY
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Every subsheaf of a constructible sheaf of modules over a finite commutative ring
on the small etale site of a Noetherian scheme is constructible (Stacks, Tag 03RY). -/
theorem isConstructibleEtaleModuleSheaf_of_mono_noetherian
    {T : Scheme.{u}} [IsNoetherian T] {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]
    {G F : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (i : G ⟶ F) [Mono i] (hF : IsConstructibleEtaleModuleSheaf F) :
    IsConstructibleEtaleModuleSheaf G := by
  have : IsConstructibleSheaf F :=
    (isConstructibleEtaleModuleSheaf_iff_isConstructibleSheaf F).mp hF
  exact (isConstructibleEtaleModuleSheaf_iff_isConstructibleSheaf G).mpr
    (constructible_of_mono_noetherian i)

end AlgebraicGeometry.Scheme
