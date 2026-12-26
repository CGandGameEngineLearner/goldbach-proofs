/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.JapaneseDomain
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.PowerSeriesN2Aux
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# Power series over a Japanese domain

Over a Noetherian N-2 domain, the one-variable formal power series ring is a Noetherian N-2
domain.

## References

* [Stacks, Tag 032Q]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe u

namespace PowerSeries

/-- Over a Noetherian N-2 domain, the one-variable formal power series ring is a
Noetherian N-2 domain. -/
theorem noetherian_domain_isN2 (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (hR : IsN2 R (FractionRing R)) :
    IsNoetherianRing (PowerSeries R) ∧
      IsDomain (PowerSeries R) ∧
      IsN2 (PowerSeries R) (FractionRing (PowerSeries R)) := by
  exact ⟨inferInstance, inferInstance, isN2_power_series R hR⟩

end PowerSeries
