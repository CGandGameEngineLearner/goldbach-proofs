/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.CoherentIntegralFiltration
public import Mathlib.AlgebraicGeometry.Noetherian
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.CoherentIntegralFiltrationIdealSumZero
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.CoherentIntegralFiltrationIdealSumStep

/-! # Filtering a finite sum of an integral ideal pushforward

## References

* Stacks Project, Tag 01YF
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Modules

/-- The pushforward of a finite sum of one nonzero coherent ideal on an integral
closed subscheme has the required filtration (Stacks, Tag 01YF). -/
theorem coherentIntegralFiltration_ideal_sum
    {X Z : Scheme.{u}} [IsLocallyNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (r : ℕ) (I : Z.IdealSheafData) (hne : I ≠ ⊥)
    (hI : RingedSpace.IsCoherent Z.toRingedSpace I.toModules) :
    HasCoherentIntegralFiltration
      ((pushforward i).obj (∐ fun _ : Fin r => I.toModules)) := by
  induction r with
  | zero => exact coherentIntegralFiltration_ideal_sum_zero i I
  | succ r ih => exact coherentIntegralFiltration_ideal_sum_succ i r I hne hI ih

end AlgebraicGeometry.Scheme.Modules
