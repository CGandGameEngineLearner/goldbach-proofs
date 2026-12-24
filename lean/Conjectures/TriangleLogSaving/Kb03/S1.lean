import Mathlib
import Conjectures.TriangleLogSaving.Kb03.Areas

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma region1 : sectionOK 1 2 = true := by decide +kernel

end OnePoint
