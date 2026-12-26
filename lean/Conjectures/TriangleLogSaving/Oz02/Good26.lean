import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj26

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good26 (hfull : Full) : Valid false 26 :=
  recover hfull v26 26 false b26 rows26 tri26 (by decide +kernel)

end OZFinite
