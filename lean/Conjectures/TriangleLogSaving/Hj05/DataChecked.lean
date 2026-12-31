import Conjectures.TriangleLogSaving.Hj05.DataP
import Conjectures.TriangleLogSaving.Hj05.DataQ

namespace H5

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem dataP_ok : dataP = sieveP := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem dataQ_ok : dataQ = sieveQ := by decide +kernel

end H5
