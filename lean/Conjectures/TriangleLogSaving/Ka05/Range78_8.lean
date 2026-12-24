import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range78_6

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass78_8 : run 78 142 11 = true := by decide +kernel

end RepairFamily
