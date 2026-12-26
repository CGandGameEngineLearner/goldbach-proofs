import Conjectures.TriangleLogSaving.Pa05.OV.Signals

/- SPDX-License-Identifier: Apache-2.0
Adapted from lausegeorge, Nx01, goldbach-proofs,
commit 88b09b7f12c5d2683f88a6d290bc242fe1374961.
Modified for OV01 with 181 rows and ten null relations. -/

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
lemma piece248 : ∀ j : Fin 62, Attains (248+j.val) := by decide +kernel

end XFour
