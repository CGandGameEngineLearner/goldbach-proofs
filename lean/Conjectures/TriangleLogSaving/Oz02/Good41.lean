import Conjectures.TriangleLogSaving.Oz02.Recover
import Conjectures.TriangleLogSaving.Oz02.Proj41

namespace OZFinite

set_option maxRecDepth 350000 in
set_option maxHeartbeats 80000000 in
theorem good41 (hfull : Full) : Valid false 41 :=
  recover hfull v41 41 false b41 rows41 tri41 (by decide +kernel)

end OZFinite
