import Mathlib
import Conjectures.TriangleLogSaving.Kb03.S5

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma region8 : sectionOK 13 3 = true := by decide +kernel

end OnePoint
