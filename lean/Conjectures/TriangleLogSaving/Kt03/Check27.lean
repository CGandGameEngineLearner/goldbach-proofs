import Conjectures.TriangleLogSaving.Kt03.Groups

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.Check27 (goldbach-proofs f805fa5b39). -/

namespace KTThree
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root27 : ∀ i : Fin 43, goodRoot (88+i.val) = true := by decide +kernel

end KTThree
