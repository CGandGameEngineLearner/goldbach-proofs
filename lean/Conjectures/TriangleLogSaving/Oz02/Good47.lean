import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj47

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good47 (hfull : Full) : Valid true 47 :=
  recover hfull v47 47 true b47 rows47 tri47 (by decide +kernel)

end OZFinite
