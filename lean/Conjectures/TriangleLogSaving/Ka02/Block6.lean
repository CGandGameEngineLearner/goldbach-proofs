import Mathlib
import Conjectures.TriangleLogSaving.Ka02.Block3

namespace RepairDual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma test6 : audit 141 28 = true := by decide +kernel

end RepairDual
