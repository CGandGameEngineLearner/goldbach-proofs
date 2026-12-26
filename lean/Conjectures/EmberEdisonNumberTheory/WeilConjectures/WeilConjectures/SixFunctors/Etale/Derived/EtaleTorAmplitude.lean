/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.DerivedCategories
public import Mathlib.Algebra.Homology.Additive

/-!
# Tor amplitude for etale sheaves

The bounded interval predicate is the existing
`AlgebraicGeometry.Etale.DerivedCategory.hasTorAmplitudeIn` in
`WeilConjectures.SixFunctors.Etale.Derived.Coefficients`: for every sheaf in degree zero,
it requires vanishing of the derived tensor cohomology in degrees `q < a ∨ b < q`.
It permits empty intervals. We add only the lower-bounded variant.

A bounded complex of flat sheaves supported in `[a,b]` has this Tor amplitude;
that property is not an additional clause of either definition. Boundedness alone
is insufficient.

## References

* [Stacks, Tag 08FZ]
* [Stacks, Tag 0F1M]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Etale

/-- Tor amplitude in `[a, ∞)`: for every etale sheaf of `Λ`-modules placed in degree zero,
all cohomology sheaves of its derived tensor with `E` vanish below `a`.
The bounded variant is the existing `DerivedCategory.hasTorAmplitudeIn`. -/
def DerivedCategory.hasTorAmplitudeGE (Λ : Type (u + 1)) [CommRing Λ] (T : Scheme.{u})
    (a : ℤ) : ObjectProperty (DerivedCategoryModule Λ T) :=
  fun E ↦ ∀ (M : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (i : ℤ), i < a →
    IsZero ((_root_.DerivedCategory.homologyFunctor _ i).obj
      (((derivedTensor (ModuleCat.{u + 1} Λ) T).obj E).obj
        ((_root_.DerivedCategory.singleFunctor _ 0).obj M)))

end AlgebraicGeometry.Etale
