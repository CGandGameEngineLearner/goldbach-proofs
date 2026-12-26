import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test22_0 : block 946 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test22_1 : block 960 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test22_2 : block 974 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part22 : block 946 43 = true :=
  @merge 946 14 29 test22_0 (@merge 960 14 15 test22_1 test22_2)

end OW03.Mid
