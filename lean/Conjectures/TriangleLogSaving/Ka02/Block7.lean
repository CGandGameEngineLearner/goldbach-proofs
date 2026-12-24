import Mathlib
import Conjectures.TriangleLogSaving.Ka02.Block4

namespace RepairDual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma test7 : audit 169 6 = true := by decide +kernel

end RepairDual
