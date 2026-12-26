import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj42

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good42 (hfull : Full) : Valid false 42 :=
  recover hfull v42 42 false b42 rows42 tri42 (by decide +kernel)

end OZFinite
