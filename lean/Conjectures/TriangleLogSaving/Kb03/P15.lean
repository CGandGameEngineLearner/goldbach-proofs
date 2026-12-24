import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P14

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed15 : run 145 23 = true := by decide +kernel

end OnePoint
