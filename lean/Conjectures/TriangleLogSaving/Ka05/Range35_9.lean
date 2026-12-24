import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range35_7

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass35_9 : run 35 153 23 = true := by decide +kernel

end RepairFamily
