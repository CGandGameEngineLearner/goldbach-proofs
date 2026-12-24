import Conjectures.TriangleLogSaving.Kt03.Groups

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.Check24 (goldbach-proofs f805fa5b39). -/

namespace KTThree
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root24 : ∀ i : Fin 4, goodRoot (24+i.val) = true := by decide +kernel

end KTThree
