import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P8

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed9 : run 17 52 = true := by decide +kernel

end OnePoint
