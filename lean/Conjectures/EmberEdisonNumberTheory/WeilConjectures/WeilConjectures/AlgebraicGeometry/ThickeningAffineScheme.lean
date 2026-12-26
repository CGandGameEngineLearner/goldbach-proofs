/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Thickening
public import Mathlib.AlgebraicGeometry.AffineScheme
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SurjectiveUniversallyClosedAffineTarget

/-!
# Affineness of a thickening

## References

* [Stacks, Tag 06AD]
* [Stacks, Tag 05YU]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A thickening of an affine scheme is affine.
-/
theorem isAffine_of_isThickening {X X' : Scheme.{u}} (i : X ⟶ X')
    (hi : IsThickening i) [IsAffine X] : IsAffine X' := by
  let : IsClosedImmersion i := hi.1
  let : Surjective i := hi.2
  exact isAffine_of_surjective_of_universallyClosed i

end AlgebraicGeometry
