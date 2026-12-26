import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test23_0 : block 989 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test23_1 : block 1003 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test23_2 : block 1017 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part23 : block 989 43 = true :=
  @merge 989 14 29 test23_0 (@merge 1003 14 15 test23_1 test23_2)

end OW03.Mid
