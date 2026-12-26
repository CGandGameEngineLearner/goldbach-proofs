import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test10_0 : block 430 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test10_1 : block 444 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test10_2 : block 458 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part10 : block 430 43 = true :=
  @merge 430 14 29 test10_0 (@merge 444 14 15 test10_1 test10_2)

end OW03.Mid
