import Conjectures.TriangleLogSaving.Kt03.Groups

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.Check28 (goldbach-proofs f805fa5b39). -/

namespace KTThree
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root28 : ∀ i : Fin 45, goodRoot (131+i.val) = true := by decide +kernel

end KTThree
