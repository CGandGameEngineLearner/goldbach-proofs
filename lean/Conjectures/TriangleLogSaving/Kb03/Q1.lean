import Mathlib
import Conjectures.TriangleLogSaving.Kb03.S10

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma pair1 : pairsAt 85 = true := by decide +kernel

end OnePoint
