import Conjectures.TriangleLogSaving.Ov01.Tally

namespace OV01

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check2 : audit [2] 0 92 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check7 : audit [7] 0 54 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check11 : audit [11] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check17 : audit [17] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check21 : audit [21] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check39 : audit [39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] 14 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check100 : audit [100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] 22 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check141 : audit [141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153] 5 0 := by decide +kernel

end OV01
