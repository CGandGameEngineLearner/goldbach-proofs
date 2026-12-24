import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P11

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed12 : run 99 18 = true := by decide +kernel

end OnePoint
