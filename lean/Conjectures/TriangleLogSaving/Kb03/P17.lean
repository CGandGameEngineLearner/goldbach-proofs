import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P16

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed17 : run 173 3 = true := by decide +kernel

end OnePoint
