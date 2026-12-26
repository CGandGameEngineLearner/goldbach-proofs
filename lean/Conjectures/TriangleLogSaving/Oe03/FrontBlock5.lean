import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line10Part0 : rangeSliceAll 11 25 (mid 10) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line10Part1 : rangeSliceAll 36 83 (mid 10) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line10Part2 : rangeSliceAll 119 52 (mid 10) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line11Part0 : rangeSliceAll 12 26 (mid 11) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line11Part1 : rangeSliceAll 38 108 (mid 11) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line11Part2 : rangeSliceAll 146 25 (mid 11) = true := by decide +kernel

end O3
