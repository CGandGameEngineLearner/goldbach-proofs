import Conjectures.TriangleLogSaving.Nc03.KModFast

namespace NC03Core

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
theorem h_c4A_0 : rangeSliceAll 0 44 (checkC4Fast uCoefTabA) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
theorem h_c4A_1 : rangeSliceAll 44 44 (checkC4Fast uCoefTabA) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
theorem h_c4A_2 : rangeSliceAll 88 44 (checkC4Fast uCoefTabA) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
theorem h_c4A_3 : rangeSliceAll 132 43 (checkC4Fast uCoefTabA) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
theorem h_c4B_0 : rangeSliceAll 0 44 (checkC4Fast uCoefTabB) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
theorem h_c4B_1 : rangeSliceAll 44 44 (checkC4Fast uCoefTabB) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
theorem h_c4B_2 : rangeSliceAll 88 44 (checkC4Fast uCoefTabB) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 120000000 in
theorem h_c4B_3 : rangeSliceAll 132 43 (checkC4Fast uCoefTabB) = true := by decide +kernel

end NC03Core
