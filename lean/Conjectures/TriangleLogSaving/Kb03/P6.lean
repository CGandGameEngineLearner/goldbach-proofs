import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P5

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed6 : run 6 2 = true := by decide +kernel

end OnePoint
