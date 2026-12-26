import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line0Part0 : rangeSliceAll 1 18 (mid 0) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line0Part1 : rangeSliceAll 19 33 (mid 0) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line0Part2 : rangeSliceAll 52 119 (mid 0) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line1Part0 : rangeSliceAll 2 19 (mid 1) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line1Part1 : rangeSliceAll 21 35 (mid 1) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line1Part2 : rangeSliceAll 56 115 (mid 1) = true := by decide +kernel

end O3
