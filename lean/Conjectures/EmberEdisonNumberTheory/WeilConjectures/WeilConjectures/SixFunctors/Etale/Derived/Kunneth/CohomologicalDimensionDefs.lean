/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriek

/-!
# Finite cohomological dimension: definitions

The predicates `AlgebraicGeometry.Etale.HasFiniteCohomologicalDimension` (on a scheme) and
`AlgebraicGeometry.Etale.HasFiniteCohomologicalDimensionMorphism` (on a morphism). Their basic
properties are in `WeilConjectures.SixFunctors.Etale.Derived.Kunneth.CohomologicalDimension`.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry

open Scheme

namespace Etale

variable (Λ : Type (u + 1)) [CommRing Λ]

section Defs

variable (X : Scheme.{u})

/-- The scheme `X` has *finite cohomological dimension* for sheaves of `Λ`-modules if there is a
`d` with `H^q(X, F) = 0` for every étale sheaf `F` of `Λ`-modules and every `q > d`. For a torsion
ring `Λ` this follows from finiteness of the torsion étale cohomological dimension `cd(X)`. -/
def HasFiniteCohomologicalDimension : Prop :=
  ∃ d : ℤ, ∀ (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (q : ℤ), d < q →
    IsZero ((cohomology (ModuleCat.{u + 1} Λ) X q).obj
      ((DerivedCategory.singleFunctor _ 0).obj F))

variable {X} in
/-- The morphism `f` has *finite cohomological dimension* for sheaves of `Λ`-modules if there is
a `d` with `R^q f_* F = 0` for every étale sheaf `F` of `Λ`-modules and every `q > d`. -/
def HasFiniteCohomologicalDimensionMorphism {Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ d : ℤ, ∀ (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (q : ℤ), d < q →
    IsZero ((DerivedCategory.homologyFunctor _ q).obj
      ((R((f)_*[ModuleCat.{u + 1} Λ])).obj ((DerivedCategory.singleFunctor _ 0).obj F)))

end Defs

end Etale

end AlgebraicGeometry
