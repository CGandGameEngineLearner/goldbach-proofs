import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test21_0 : block 903 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test21_1 : block 917 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test21_2 : block 931 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part21 : block 903 43 = true :=
  @merge 903 14 29 test21_0 (@merge 917 14 15 test21_1 test21_2)

end OW03.Mid
