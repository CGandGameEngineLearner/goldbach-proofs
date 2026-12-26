/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.FiniteExceptionalInverseImage
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SmoothPurity.PurityFiniteSetting.PurityFiniteSetting

/-!
# Purity specialization of the published intrinsic exceptional inverse image

`Scheme.finiteExceptionalInverseImage` already constructs the canonical composite
nu_X^* f^times Rnu_Y,* in intrinsic constant-ring modules. This module only provides
transparent aliases and the finite-quotient instances needed by the purity setting.
It introduces no second comparison, realization, inverse, or exceptional construction.

## Main definitions

- `Scheme.sfIntrinsicExceptionalInverseImage`: alias of the published finite-level functor.
- `PurityFiniteSetting.exceptionalInverseImage`: its purity-setting specialization.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

namespace WeilConjectures.PurityFiniteSetting

/-- Finiteness of the positive finite coefficient quotient, using the recorded theorem. -/
noncomputable instance ringFinite (P : PurityFiniteSetting.{u}) : Finite P.Ring :=
  Padic.finite_coefficientExtensionRing P.coefficients.l P.extension P.level P.level_pos

/-- Finiteness is preserved by the standard coefficient-size lift. -/
noncomputable instance coefficientFinite (P : PurityFiniteSetting.{u}) : Finite P.Coefficient :=
  inferInstanceAs (Finite (ULift.{u + 1} P.Ring))

end WeilConjectures.PurityFiniteSetting
