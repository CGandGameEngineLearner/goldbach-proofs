import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test19_0 : block 817 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test19_1 : block 831 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test19_2 : block 845 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part19 : block 817 43 = true :=
  @merge 817 14 29 test19_0 (@merge 831 14 15 test19_1 test19_2)

end OW03.Mid
