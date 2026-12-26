import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test11_0 : block 473 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test11_1 : block 487 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test11_2 : block 501 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part11 : block 473 43 = true :=
  @merge 473 14 29 test11_0 (@merge 487 14 15 test11_1 test11_2)

end OW03.Mid
