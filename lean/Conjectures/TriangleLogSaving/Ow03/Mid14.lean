import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test14_0 : block 602 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test14_1 : block 616 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test14_2 : block 630 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part14 : block 602 43 = true :=
  @merge 602 14 29 test14_0 (@merge 616 14 15 test14_1 test14_2)

end OW03.Mid
