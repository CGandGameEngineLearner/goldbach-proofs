import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test18_0 : block 774 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test18_1 : block 788 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test18_2 : block 802 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part18 : block 774 43 = true :=
  @merge 774 14 29 test18_0 (@merge 788 14 15 test18_1 test18_2)

end OW03.Mid
