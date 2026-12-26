import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test7_0 : block 301 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test7_1 : block 315 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test7_2 : block 329 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part7 : block 301 43 = true :=
  @merge 301 14 29 test7_0 (@merge 315 14 15 test7_1 test7_2)

end OW03.Mid
