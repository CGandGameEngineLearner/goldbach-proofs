import Mathlib
import Conjectures.TriangleLogSaving.Kb03.Q0

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma pair3 : pairsAt 91 = true := by decide +kernel

end OnePoint
