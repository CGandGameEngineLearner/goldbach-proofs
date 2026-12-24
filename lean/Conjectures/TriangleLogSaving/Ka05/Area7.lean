import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Area6

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma area7 : groupOK 22 4 = true := by decide +kernel

end RepairFamily
