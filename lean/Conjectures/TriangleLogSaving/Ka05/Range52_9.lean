import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range52_7

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass52_9 : run 52 153 23 = true := by decide +kernel

end RepairFamily
