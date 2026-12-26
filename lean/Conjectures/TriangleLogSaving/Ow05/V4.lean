import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Focus

namespace F.Cup
set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem seg4 : ((List.range' 3200 800).all testV) = true := by decide +kernel
end F.Cup
