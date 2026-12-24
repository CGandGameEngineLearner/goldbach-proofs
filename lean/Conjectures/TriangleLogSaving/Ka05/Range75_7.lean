import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range75_5

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass75_7 : run 75 116 26 = true := by decide +kernel

end RepairFamily
