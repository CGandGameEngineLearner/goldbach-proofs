import Mathlib
import Conjectures.TriangleLogSaving.Ka02.Rank

namespace RepairDual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma test1 : audit 3 3 = true := by decide +kernel

end RepairDual
