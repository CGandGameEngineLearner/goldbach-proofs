import Conjectures.TriangleLogSaving.Ov01.Tally

namespace OV01

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check3 : audit [3] 0 67 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check8 : audit [8] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check12 : audit [12] 0 30 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check18 : audit [18] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check22 : audit [22, 23] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check53 : audit [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67] 22 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check113 : audit [113, 114, 115, 116, 117, 118, 119, 120] 18 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check154 : audit [154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171] 1 0 := by decide +kernel

end OV01
