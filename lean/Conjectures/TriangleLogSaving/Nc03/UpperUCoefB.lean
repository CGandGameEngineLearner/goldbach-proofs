import Conjectures.TriangleLogSaving.Nc03.Core03

namespace NC03Core

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_uCoefB_0 : rangeSliceAll 0 57 (fun c => uCoefTabB c == uCoefCalc uMaskB c) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_uCoefB_1 : rangeSliceAll 57 57 (fun c => uCoefTabB c == uCoefCalc uMaskB c) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_uCoefB_2 : rangeSliceAll 114 57 (fun c => uCoefTabB c == uCoefCalc uMaskB c) = true := by decide +kernel

end NC03Core
