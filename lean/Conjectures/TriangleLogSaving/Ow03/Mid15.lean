import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test15_0 : block 645 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test15_1 : block 659 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test15_2 : block 673 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part15 : block 645 43 = true :=
  @merge 645 14 29 test15_0 (@merge 659 14 15 test15_1 test15_2)

end OW03.Mid
