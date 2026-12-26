import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart32 : rangeSliceAll 79 3 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart33 : rangeSliceAll 82 3 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart34 : rangeSliceAll 85 4 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart35 : rangeSliceAll 89 4 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart36 : rangeSliceAll 93 5 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart37 : rangeSliceAll 98 6 front = true := by decide +kernel

end O3
