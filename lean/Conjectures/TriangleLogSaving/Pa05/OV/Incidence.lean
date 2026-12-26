import Conjectures.TriangleLogSaving.Pa05.OV.Data

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma rowOK : ∀ i ∈ I, r i ⊆ D ∧ (r i).card ≤ 56 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma ptsOK : ∀ x ∈ D, (I.filter fun i => x ∈ r i) = pts x := by decide +kernel

end XFour
