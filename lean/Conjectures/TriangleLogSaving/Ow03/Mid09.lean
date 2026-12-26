import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test9_0 : block 387 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test9_1 : block 401 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test9_2 : block 415 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part9 : block 387 43 = true :=
  @merge 387 14 29 test9_0 (@merge 401 14 15 test9_1 test9_2)

end OW03.Mid
