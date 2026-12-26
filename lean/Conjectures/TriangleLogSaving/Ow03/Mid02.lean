import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test2_0 : block 86 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test2_1 : block 100 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test2_2 : block 114 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part2 : block 86 43 = true :=
  @merge 86 14 29 test2_0 (@merge 100 14 15 test2_1 test2_2)

end OW03.Mid
