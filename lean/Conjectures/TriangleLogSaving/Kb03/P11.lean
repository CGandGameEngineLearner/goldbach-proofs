import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P10

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed11 : run 89 10 = true := by decide +kernel

end OnePoint
