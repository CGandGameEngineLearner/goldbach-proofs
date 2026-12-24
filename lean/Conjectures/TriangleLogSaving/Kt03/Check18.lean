import Conjectures.TriangleLogSaving.Kt03.Groups

/- SPDX-License-Identifier: Apache-2.0
   Modified for KT03 from xc01, Kc05.Check18 (goldbach-proofs f805fa5b39). -/

namespace KTThree
open Finset
set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root18 : ∀ i : Fin 1, goodRoot (18+i.val) = true := by decide +kernel

end KTThree
