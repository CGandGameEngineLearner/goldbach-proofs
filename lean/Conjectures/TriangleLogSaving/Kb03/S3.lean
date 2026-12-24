import Mathlib
import Conjectures.TriangleLogSaving.Kb03.S0

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma region3 : sectionOK 4 1 = true := by decide +kernel

end OnePoint
