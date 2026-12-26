import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj50

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good50 (hfull : Full) : Valid false 50 :=
  recover hfull v50 50 false b50 rows50 tri50 (by decide +kernel)

end OZFinite
