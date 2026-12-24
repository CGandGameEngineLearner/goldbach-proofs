import Mathlib
import Conjectures.TriangleLogSaving.Ka02.Block1

namespace RepairDual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma test4 : audit 85 28 = true := by decide +kernel

end RepairDual
