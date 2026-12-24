import Mathlib
import Conjectures.TriangleLogSaving.Ka02.Rank

namespace RepairDual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma test2 : audit 6 7 = true := by decide +kernel

end RepairDual
