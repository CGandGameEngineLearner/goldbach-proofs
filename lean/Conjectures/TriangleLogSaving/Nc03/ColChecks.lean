import Conjectures.TriangleLogSaving.Nc03.RawData

namespace NC03Core

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem h_colMask0 : rangeSliceAll 0 42 checkColMask = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem h_colMask1 : rangeSliceAll 42 42 checkColMask = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem h_colMask2 : rangeSliceAll 84 42 checkColMask = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem h_colMask3 : rangeSliceAll 126 43 checkColMask = true := by decide +kernel

end NC03Core
