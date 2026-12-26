import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Weights

namespace F.Run
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem batch2 : ((List.range' 118 26).all sub) = true := by decide +kernel
end F.Run
