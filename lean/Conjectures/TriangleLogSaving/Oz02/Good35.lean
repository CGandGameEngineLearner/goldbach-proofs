import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj35

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good35 (hfull : Full) : Valid false 35 :=
  recover hfull v35 35 false b35 rows35 tri35 (by decide +kernel)

end OZFinite
