import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test12_0 : block 516 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test12_1 : block 530 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test12_2 : block 544 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part12 : block 516 43 = true :=
  @merge 516 14 29 test12_0 (@merge 530 14 15 test12_1 test12_2)

end OW03.Mid
