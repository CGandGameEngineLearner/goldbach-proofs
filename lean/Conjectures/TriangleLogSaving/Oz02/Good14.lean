import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj14

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good14 (hfull : Full) : Valid false 14 :=
  recover hfull v14 14 false b14 rows14 tri14 (by decide +kernel)

end OZFinite
