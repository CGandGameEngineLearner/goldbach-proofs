import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P0

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed1 : run 1 1 = true := by decide +kernel

end OnePoint
