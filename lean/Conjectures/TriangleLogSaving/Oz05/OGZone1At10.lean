import Conjectures.TriangleLogSaving.Oz05.OGCalc

namespace OZG

set_option maxRecDepth 32768 in
set_option maxHeartbeats 170000000 in
theorem verified1At10 : zone 1 10 3 = true := by
  decide +kernel

end OZG
