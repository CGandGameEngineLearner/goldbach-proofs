import Conjectures.TriangleLogSaving.Nc03.Core03

namespace NC03Core

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_uMasks : checkUMasks03 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_monoA : checkReplMono03 uMaskA = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_monoB : checkReplMono03 uMaskB = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_mono60 : checkRow60Mono03 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_excA : checkExc60 uCoefTabA = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_excB : checkExc60 uCoefTabB = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem h_c0 : checkC0All = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem h_c1 : rangeAll 175 checkC1For = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_no5_0 : rangeSliceAll 0 44 checkNo5AndRepl = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_no5_1 : rangeSliceAll 44 44 checkNo5AndRepl = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_no5_2 : rangeSliceAll 88 44 checkNo5AndRepl = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem h_no5_3 : rangeSliceAll 132 43 checkNo5AndRepl = true := by decide +kernel

end NC03Core
