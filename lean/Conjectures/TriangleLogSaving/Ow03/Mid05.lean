import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test5_0 : block 215 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test5_1 : block 229 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test5_2 : block 243 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part5 : block 215 43 = true :=
  @merge 215 14 29 test5_0 (@merge 229 14 15 test5_1 test5_2)

end OW03.Mid
