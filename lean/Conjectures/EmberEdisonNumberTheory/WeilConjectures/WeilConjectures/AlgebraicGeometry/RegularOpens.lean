/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Regular

/-!
# Open subschemes of regular schemes are regular
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

namespace AlgebraicGeometry

/-- An open subscheme of a regular scheme is regular. -/
instance IsRegular.opens {X : Scheme.{u}} [IsRegular X] (U : X.Opens) : IsRegular U :=
  ⟨isRegularLocalRing_stalk_of_etale U.ι fun _ ↦ inferInstance⟩

end AlgebraicGeometry
