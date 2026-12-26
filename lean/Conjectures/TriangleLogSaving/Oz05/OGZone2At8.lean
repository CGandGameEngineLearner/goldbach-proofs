import Conjectures.TriangleLogSaving.Oz05.OGCalc

namespace OZG

set_option maxRecDepth 32768 in
set_option maxHeartbeats 170000000 in
theorem verified2At8 : zone 2 8 2 = true := by
  decide +kernel

end OZG
