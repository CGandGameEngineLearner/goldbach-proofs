import Mathlib
import Conjectures.TriangleLogSaving.Kb03.S2

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma region5 : sectionOK 6 1 = true := by decide +kernel

end OnePoint
