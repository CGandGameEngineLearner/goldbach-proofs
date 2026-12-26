import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test16_0 : block 688 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test16_1 : block 702 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test16_2 : block 716 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part16 : block 688 43 = true :=
  @merge 688 14 29 test16_0 (@merge 702 14 15 test16_1 test16_2)

end OW03.Mid
