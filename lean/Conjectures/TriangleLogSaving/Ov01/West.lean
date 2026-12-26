import Conjectures.TriangleLogSaving.Ov01.Tally

namespace OV01

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check4 : audit [4, 5] 0 49 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check9 : audit [9] 0 34 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check13 : audit [13, 14] 0 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check19 : audit [19] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check24 : audit [24, 25] 0 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check68 : audit [68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] 15 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check121 : audit [121, 122, 123, 124, 125, 126, 127, 128] 32 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check172 : audit [172, 173, 174, 175, 176, 177, 178, 179, 180] 0 0 := by decide +kernel

end OV01
