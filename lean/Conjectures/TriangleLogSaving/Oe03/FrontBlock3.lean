import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line6Part0 : rangeSliceAll 7 22 (mid 6) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line6Part1 : rangeSliceAll 29 51 (mid 6) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line6Part2 : rangeSliceAll 80 91 (mid 6) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line7Part0 : rangeSliceAll 8 23 (mid 7) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line7Part1 : rangeSliceAll 31 57 (mid 7) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line7Part2 : rangeSliceAll 88 83 (mid 7) = true := by decide +kernel

end O3
