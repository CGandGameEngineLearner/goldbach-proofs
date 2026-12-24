import Mathlib
import Conjectures.TriangleLogSaving.Kb03.S8

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma region11 : sectionOK 24 14 = true := by decide +kernel

end OnePoint
