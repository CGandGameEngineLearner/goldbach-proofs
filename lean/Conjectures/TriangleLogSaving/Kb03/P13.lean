import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P12

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed13 : run 117 13 = true := by decide +kernel

end OnePoint
