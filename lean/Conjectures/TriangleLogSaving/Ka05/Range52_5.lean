import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Range52_3

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma pass52_5 : run 52 65 26 = true := by decide +kernel

end RepairFamily
