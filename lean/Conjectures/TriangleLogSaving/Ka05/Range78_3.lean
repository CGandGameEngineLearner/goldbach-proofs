import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range78_1

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass78_3 : run 78 7 5 = true := by decide +kernel

end RepairFamily
