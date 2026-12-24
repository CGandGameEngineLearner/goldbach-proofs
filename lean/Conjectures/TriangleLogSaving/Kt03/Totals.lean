import Conjectures.TriangleLogSaving.Kt03.Inv

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.Totals (goldbach-proofs f805fa5b39). -/

namespace KTThree
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma totalOK : ∀ j ∈ I, (∑ i ∈ I, adj j i) = totals.getD j 0 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma vecOK : ∀ i ∈ I, vec i = (adj 171 i, adj 172 i, adj 173 i, adj 174 i, adj 175 i) := by decide +kernel

end KTThree
