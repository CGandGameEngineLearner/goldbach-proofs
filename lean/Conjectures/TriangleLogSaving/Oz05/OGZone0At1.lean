import Conjectures.TriangleLogSaving.Oz05.OGCalc

namespace OZG

set_option maxRecDepth 32768 in
set_option maxHeartbeats 170000000 in
theorem verified0At1 : zone 0 1 1 = true := by
  decide +kernel

end OZG
