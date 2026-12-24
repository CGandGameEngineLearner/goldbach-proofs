import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Area2

namespace RepairFamily
open Finset Extra
open JRSeven (D)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 160000000 in
lemma area3 : groupOK 9 3 = true := by decide +kernel

end RepairFamily
