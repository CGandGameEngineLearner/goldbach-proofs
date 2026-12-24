import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P1

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed2 : run 2 1 = true := by decide +kernel

end OnePoint
