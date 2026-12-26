/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Ample
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.TensorPullback
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Modules.InvertiblePullbackTensor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Modules.Invertible
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Modules.TensorPowerSectionNonvanishingPullback

/-! # Pullback of an ample invertible module

## References

* Stacks Project, Tag 0892
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

open CategoryTheory
open AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- An affine pullback preserves ampleness (Stacks, Tag 0892). -/
theorem isAmple_tensorPullback_of_isAffineHom {X Y : Scheme.{u}} (g : Y ⟶ X)
    [IsAffineHom g] (L : X.Modules) [L.IsInvertible] (hL : IsAmple X L) :
    @IsAmple Y ((tensorPullback g).obj L) ((invertible_pullback_tensor g).1 L).2 := by
  have : CompactSpace X := hL.1
  refine ⟨QuasiCompact.compactSpace_of_compactSpace g, ?_⟩
  intro y
  obtain ⟨n, hn, s, U, hy, hU, hUs⟩ := hL.2 (g y)
  obtain ⟨t, ht⟩ := exists_tensorPow_section_nonvanishing_pullback g L n hn s
  refine ⟨n, hn, t, g ⁻¹ᵁ U, hy, hU.preimage g, ?_⟩
  intro z
  change g z ∈ U ↔ z ∈ nonvanishingLocus _ t
  rw [ht]
  exact hUs (g z)

end AlgebraicGeometry.Scheme.Modules
