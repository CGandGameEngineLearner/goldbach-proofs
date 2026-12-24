import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P2

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed3 : run 3 1 = true := by decide +kernel

end OnePoint
