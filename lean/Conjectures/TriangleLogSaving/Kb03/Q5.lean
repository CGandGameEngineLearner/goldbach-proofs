import Mathlib
import Conjectures.TriangleLogSaving.Kb03.Q2

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma pair5 : pairsAt 109 = true := by decide +kernel

end OnePoint
