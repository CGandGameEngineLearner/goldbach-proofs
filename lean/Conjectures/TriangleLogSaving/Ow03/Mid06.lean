import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test6_0 : block 258 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test6_1 : block 272 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test6_2 : block 286 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part6 : block 258 43 = true :=
  @merge 258 14 29 test6_0 (@merge 272 14 15 test6_1 test6_2)

end OW03.Mid
