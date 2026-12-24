import Mathlib
import Conjectures.TriangleLogSaving.Kb03.Q1

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma pair4 : pairsAt 105 = true := by decide +kernel

end OnePoint
