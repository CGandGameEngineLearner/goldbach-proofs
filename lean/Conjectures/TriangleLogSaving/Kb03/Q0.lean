import Mathlib
import Conjectures.TriangleLogSaving.Kb03.S9

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma pair0 : pairsAt 76 = true := by decide +kernel

end OnePoint
