import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range29_9

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass30_1 : run 30 2 2 = true := by decide +kernel

end RepairFamily
