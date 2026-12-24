import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range29_0

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass29_2 : run 29 4 3 = true := by decide +kernel

end RepairFamily
