import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test0_0 : block 0 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test0_1 : block 14 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test0_2 : block 28 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part0 : block 0 43 = true :=
  @merge 0 14 29 test0_0 (@merge 14 14 15 test0_1 test0_2)

end OW03.Mid
