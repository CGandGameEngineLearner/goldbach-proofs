/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.PurCompactSupport.IntegralCompactSupportCoefficientData
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.PurCompactSupport.FiniteFreeRestrictionDirectImageMate

/-! # Finite proper coefficient comparison invertibility

This lower statement isolates invertibility of the proper factor of the finite
coefficient comparison; the parent comparison theorem combines it with the
open factorization.

## References

* [Stacks Project, Tags 0GL5 and 0GL6]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.PurCompactSupport

/-- The proper scalar mate is invertible for the finite coefficient change. -/
def finiteProperComparison {R S : Coefficients.{u}} (a : Change R S)
    {U V : Scheme.{u}} (g : U ⟶ V) :
    proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g) ⋙
        pbcDerivedExtend (a.map V) ⟶
      pbcDerivedExtend (a.map U) ⋙
        proEtaleRingDerivedDirectImage g (S.ring V) (S.ring U) (S.pull g) :=
  ((mateEquiv (pbcDerivedScalarAdjunction (a.map U))
    (pbcDerivedScalarAdjunction (a.map V))).symm
      (TwoSquare.mk _ _ _ _
        (proEtaleRingRestrictionDerivedDirectImage g
          (R.ring V) (S.ring V) (R.ring U) (S.ring U)
          (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)).inv))

end WeilConjectures.PurCompactSupport
