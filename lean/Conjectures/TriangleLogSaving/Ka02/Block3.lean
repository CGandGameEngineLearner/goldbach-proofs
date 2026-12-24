import Mathlib
import Conjectures.TriangleLogSaving.Ka02.Block0

namespace RepairDual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma test3 : audit 13 72 = true := by decide +kernel

end RepairDual
