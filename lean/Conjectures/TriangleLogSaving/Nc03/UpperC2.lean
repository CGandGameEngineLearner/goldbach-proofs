import Conjectures.TriangleLogSaving.Nc03.Core03

namespace NC03Core

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem h_c2_0 : rangeSliceAll 0 44 checkC2For = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem h_c2_1 : rangeSliceAll 44 44 checkC2For = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem h_c2_2 : rangeSliceAll 88 44 checkC2For = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem h_c2_3 : rangeSliceAll 132 43 checkC2For = true := by decide +kernel

end NC03Core
