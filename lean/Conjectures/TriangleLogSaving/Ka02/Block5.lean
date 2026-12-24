import Mathlib
import Conjectures.TriangleLogSaving.Ka02.Block2

namespace RepairDual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma test5 : audit 113 28 = true := by decide +kernel

end RepairDual
