import Mathlib
import Conjectures.TriangleLogSaving.Kb03.Adapt

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed0 : run 0 1 = true := by decide +kernel

end OnePoint
