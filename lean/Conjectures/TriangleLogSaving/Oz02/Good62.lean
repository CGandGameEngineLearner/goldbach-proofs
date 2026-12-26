import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj62

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good62 (hfull : Full) : Valid true 62 :=
  recover hfull v62 62 true b62 rows62 tri62 (by decide +kernel)

end OZFinite
