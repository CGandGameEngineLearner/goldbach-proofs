import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test3_0 : block 129 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test3_1 : block 143 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test3_2 : block 157 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part3 : block 129 43 = true :=
  @merge 129 14 29 test3_0 (@merge 143 14 15 test3_1 test3_2)

end OW03.Mid
