/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.AmbientPullbackTensor.AmbientPullbackSiteData
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.AmbientPullbackTensor.AmbientCoefficientSequencePullbackIsoApp

/-!
# Sequence-site component of ambient coefficient pullback

The coefficient pullback map on the sequence site is invertible.

## Implementation details

The product-site inverse image is computed levelwise. The finite-stage
comparisons assemble to a morphism of compatible families, and the assembled
inverse is checked componentwise under the evaluation functors.

## References

* Stacks 03CB, 0941
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe t u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace WeilConjectures.AmbientPullbackTensor
variable (ell : ℕ) [Fact ell.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[ell] E] [FiniteDimensional ℚ_[ell] E]

/-- Sequence coefficient pullback is invertible. -/
theorem coefficientPullback_none_isIso {X Y : Scheme.{t}}
    (f : X ⟶ Y) :
    IsIso (ringMap ell E f none) := by
  let F := sheafToPresheaf (topology X none) CommRingCat.{max u (t + 1)}
  have hF : IsIso (F.map (ringMap ell E f none)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    exact coefficientPullback_none_isIso_app ell E f U.unop
  exact isIso_of_reflects_iso (ringMap ell E f none) F

end WeilConjectures.AmbientPullbackTensor
