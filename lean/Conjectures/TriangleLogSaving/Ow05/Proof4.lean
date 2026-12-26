import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Weights

namespace F.Run
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem batch4 : ((List.range' 165 19).all sub) = true := by decide +kernel
end F.Run
