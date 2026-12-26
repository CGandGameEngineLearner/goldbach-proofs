import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart38 : rangeSliceAll 104 8 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart39 : rangeSliceAll 112 13 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart40 : rangeSliceAll 125 45 front = true := by decide +kernel

end O3
