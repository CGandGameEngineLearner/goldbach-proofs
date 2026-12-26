/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.Intrinsic.ProEtaleIntrinsicExtensionByZeroAdjunction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.LowerShriek.Open.FullyFaithful

/-!
# Restriction of pro-etale extension by zero

## References

* Stacks, Tags 03DI and 09AE
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- The unit `M → j^* j_! M` is an isomorphism for the canonical open extension adjunction
on pro-etale module sheaves, in the intrinsic constant-coefficient presentation. -/
theorem sfIntrinsicOpenUnit_isIso {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (A : Type u) [CommRing A] [Finite A]
    (M : proEtaleRingModules U (proEtaleConstantRing U A)) :
    IsIso ((sfIntrinsicExtensionByZeroAdjunction j A).unit.app M) := by
  have : (sfIntrinsicExtensionByZero j A).Full := by
    dsimp only [sfIntrinsicExtensionByZero]
    infer_instance
  have : (sfIntrinsicExtensionByZero j A).Faithful := by
    dsimp only [sfIntrinsicExtensionByZero]
    infer_instance
  infer_instance

end AlgebraicGeometry.Scheme
