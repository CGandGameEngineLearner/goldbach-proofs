import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P15

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed16 : run 168 5 = true := by decide +kernel

end OnePoint
