import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line8Part0 : rangeSliceAll 9 23 (mid 8) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line8Part1 : rangeSliceAll 32 61 (mid 8) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line8Part2 : rangeSliceAll 93 78 (mid 8) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line9Part0 : rangeSliceAll 10 24 (mid 9) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line9Part1 : rangeSliceAll 34 70 (mid 9) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line9Part2 : rangeSliceAll 104 67 (mid 9) = true := by decide +kernel

end O3
