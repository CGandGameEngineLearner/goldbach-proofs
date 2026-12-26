import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test1_0 : block 43 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test1_1 : block 57 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test1_2 : block 71 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part1 : block 43 43 = true :=
  @merge 43 14 29 test1_0 (@merge 57 14 15 test1_1 test1_2)

end OW03.Mid
