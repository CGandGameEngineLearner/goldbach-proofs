import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test4_0 : block 172 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test4_1 : block 186 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test4_2 : block 200 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part4 : block 172 43 = true :=
  @merge 172 14 29 test4_0 (@merge 186 14 15 test4_1 test4_2)

end OW03.Mid
