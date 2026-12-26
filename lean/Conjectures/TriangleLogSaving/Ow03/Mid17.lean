import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test17_0 : block 731 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test17_1 : block 745 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test17_2 : block 759 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part17 : block 731 43 = true :=
  @merge 731 14 29 test17_0 (@merge 745 14 15 test17_1 test17_2)

end OW03.Mid
