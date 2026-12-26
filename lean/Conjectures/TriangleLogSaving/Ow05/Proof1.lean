import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Weights

namespace F.Run
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem batch1 : ((List.range' 40 78).all sub) = true := by decide +kernel
end F.Run
