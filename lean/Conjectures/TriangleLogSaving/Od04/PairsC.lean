import Mathlib
import Conjectures.TriangleLogSaving.Od04.Data

namespace Reed
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
theorem coverD2 : coveredD 2 = true := by
  decide +kernel
end Reed
