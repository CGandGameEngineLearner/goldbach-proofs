import Conjectures.TriangleLogSaving.Ow03.Quick

namespace OW03.Mid

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test20_0 : block 860 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test20_1 : block 874 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem test20_2 : block 888 15 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem part20 : block 860 43 = true :=
  @merge 860 14 29 test20_0 (@merge 874 14 15 test20_1 test20_2)

end OW03.Mid
