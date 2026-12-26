import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test8_0 : block 344 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test8_1 : block 358 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test8_2 : block 372 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part8 : block 344 43 = true :=
  @merge 344 14 29 test8_0 (@merge 358 14 15 test8_1 test8_2)

end OW03.Mid
