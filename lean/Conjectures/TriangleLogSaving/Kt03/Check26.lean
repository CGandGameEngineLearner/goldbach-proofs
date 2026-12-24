import Conjectures.TriangleLogSaving.Kt03.Groups

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.Check26 (goldbach-proofs f805fa5b39). -/

namespace KTThree
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root26 : ∀ i : Fin 36, goodRoot (52+i.val) = true := by decide +kernel

end KTThree
