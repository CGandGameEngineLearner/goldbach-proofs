import Mathlib
import Conjectures.TriangleLogSaving.Kb03.S11

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma pair2 : pairsAt 88 = true := by decide +kernel

end OnePoint
