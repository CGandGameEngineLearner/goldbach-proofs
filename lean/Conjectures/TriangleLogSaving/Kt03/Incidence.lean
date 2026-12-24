import Conjectures.TriangleLogSaving.Kt03.Data

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.Incidence (goldbach-proofs f805fa5b39). -/

namespace KTThree
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma rowOK : ∀ i ∈ I, r i ⊆ D ∧ (r i).card ≤ 26 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma ptsOK : ∀ x ∈ D, (I.filter fun i => x ∈ r i) = pts x := by decide +kernel

end KTThree
