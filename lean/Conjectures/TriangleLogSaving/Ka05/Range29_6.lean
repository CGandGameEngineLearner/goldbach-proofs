import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range29_4

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass29_6 : run 29 91 25 = true := by decide +kernel

end RepairFamily
