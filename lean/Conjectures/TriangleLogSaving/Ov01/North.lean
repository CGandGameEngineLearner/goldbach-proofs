import Conjectures.TriangleLogSaving.Ov01.Tally

namespace OV01

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check1 : audit [1] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check6 : audit [6] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check10 : audit [10] 0 27 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check15 : audit [15, 16] 0 38 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check20 : audit [20] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check26 : audit [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38] 15 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check83 : audit [83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] 29 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check129 : audit [129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] 14 0 := by decide +kernel

end OV01
