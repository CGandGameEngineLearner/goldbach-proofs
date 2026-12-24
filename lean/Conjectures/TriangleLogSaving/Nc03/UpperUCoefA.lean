import Conjectures.TriangleLogSaving.Nc03.Core03

namespace NC03Core

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_uCoefA_0 : rangeSliceAll 0 57 (fun c => uCoefTabA c == uCoefCalc uMaskA c) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_uCoefA_1 : rangeSliceAll 57 57 (fun c => uCoefTabA c == uCoefCalc uMaskA c) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_uCoefA_2 : rangeSliceAll 114 57 (fun c => uCoefTabA c == uCoefCalc uMaskA c) = true := by decide +kernel

end NC03Core
