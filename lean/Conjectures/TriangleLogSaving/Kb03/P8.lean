import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P7

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed8 : run 11 6 = true := by decide +kernel

end OnePoint
