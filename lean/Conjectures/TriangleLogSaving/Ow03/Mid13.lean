import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test13_0 : block 559 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test13_1 : block 573 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test13_2 : block 587 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part13 : block 559 43 = true :=
  @merge 559 14 29 test13_0 (@merge 573 14 15 test13_1 test13_2)

end OW03.Mid
