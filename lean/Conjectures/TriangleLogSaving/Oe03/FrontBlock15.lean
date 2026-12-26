import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart2 : rangeSliceAll 40 1 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart3 : rangeSliceAll 41 1 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart4 : rangeSliceAll 42 1 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart5 : rangeSliceAll 43 1 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart6 : rangeSliceAll 44 1 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart7 : rangeSliceAll 45 1 front = true := by decide +kernel

end O3
