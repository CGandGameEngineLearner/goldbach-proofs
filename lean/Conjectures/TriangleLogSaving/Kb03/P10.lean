import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P9

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed10 : run 69 20 = true := by decide +kernel

end OnePoint
