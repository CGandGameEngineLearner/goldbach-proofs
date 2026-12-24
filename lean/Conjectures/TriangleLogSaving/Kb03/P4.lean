import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P3

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed4 : run 4 1 = true := by decide +kernel

end OnePoint
