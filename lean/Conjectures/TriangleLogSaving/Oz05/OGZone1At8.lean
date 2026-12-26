import Conjectures.TriangleLogSaving.Oz05.OGCalc

namespace OZG

set_option maxRecDepth 32768 in
set_option maxHeartbeats 170000000 in
theorem verified1At8 : zone 1 8 2 = true := by
  decide +kernel

end OZG
