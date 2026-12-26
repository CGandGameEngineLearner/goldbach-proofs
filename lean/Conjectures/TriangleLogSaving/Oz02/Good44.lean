import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj44

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good44 (hfull : Full) : Valid false 44 :=
  recover hfull v44 44 false b44 rows44 tri44 (by decide +kernel)

end OZFinite
