import Mathlib
import Conjectures.TriangleLogSaving.Kb03.P13

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma packed14 : run 130 15 = true := by decide +kernel

end OnePoint
