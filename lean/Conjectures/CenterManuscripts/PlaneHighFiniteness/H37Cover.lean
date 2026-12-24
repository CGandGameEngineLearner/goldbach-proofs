import Conjectures.CenterManuscripts.PlaneHighFiniteness.H16Monic
import Conjectures.CenterManuscripts.PlaneHighFiniteness.H36Transform

/-
SPDX-License-Identifier: Apache-2.0
Plane high-genus finiteness. Independent connecting argument for the
effective Mordell bound of lsernau/abc-lean, Luke Sernau, commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, after Alpöge et al. with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Uses the verified PlaneHighDecision results by the Goldbach contributors.
The entry file includes the complete notices and Apache 2.0 license.
-/

namespace PlaneHighPort

open Curve IntermediateField

-- Pole orders 2 and 3 are both available, including in genus zero.
theorem cover_of_small_genus {K F : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsFunctionField K F] (hg : genus K F ≤ 1) :
    Covered K F := by
  obtain ⟨P⟩ : Nonempty (Place K F) := inferInstance
  have h2 := Place.mem_poleOrders_of_le (k := 2) P.deg_eq_one (by omega)
  have h3 := Place.mem_poleOrders_of_le (k := 3) P.deg_eq_one (by omega)
  obtain ⟨x, hx⟩ := Place.exists_isMonic P.deg_eq_one P.ord_uniformizer h2
  obtain ⟨y, hy⟩ := Place.exists_isMonic P.deg_eq_one P.ord_uniformizer h3
  have coprime : Nat.Coprime 2 3 := by decide
  obtain ⟨c, hc⟩ := hx.exists_isWeierstrassPair P.deg_eq_one (by decide) hy (by decide) coprime
  exact pair_cover (c := c) hc.isRoot (hx.transcendental (by decide))
    (hx.adjoin_eq_top P.deg_eq_one hy coprime)

end PlaneHighPort
