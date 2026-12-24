import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range33_8

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass35_0 : run 35 0 2 = true := by decide +kernel

end RepairFamily
