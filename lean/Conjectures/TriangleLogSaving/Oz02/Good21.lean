import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj21

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good21 (hfull : Full) : Valid true 21 :=
  recover hfull v21 21 true b21 rows21 tri21 (by decide +kernel)

end OZFinite
