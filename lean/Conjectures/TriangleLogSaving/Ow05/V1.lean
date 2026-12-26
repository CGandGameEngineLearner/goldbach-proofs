import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Focus

namespace F.Cup
set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem seg1 : ((List.range' 800 800).all testV) = true := by decide +kernel
end F.Cup
