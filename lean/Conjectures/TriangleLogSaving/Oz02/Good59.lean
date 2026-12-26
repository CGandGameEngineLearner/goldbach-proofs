import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj59

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good59 (hfull : Full) : Valid true 59 :=
  recover hfull v59 59 true b59 rows59 tri59 (by decide +kernel)

end OZFinite
