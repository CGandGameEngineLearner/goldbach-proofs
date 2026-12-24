import Mathlib
import Conjectures.TriangleLogSaving.Kb03.S7

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma region10 : sectionOK 19 5 = true := by decide +kernel

end OnePoint
