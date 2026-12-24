import Mathlib
import Conjectures.TriangleLogSaving.Kb03.S3

namespace OnePoint

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
lemma region6 : sectionOK 7 3 = true := by decide +kernel

end OnePoint
