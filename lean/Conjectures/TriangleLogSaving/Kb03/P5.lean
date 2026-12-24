import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P4

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed5 : run 5 1 = true := by decide +kernel

end OnePoint
