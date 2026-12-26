import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line4Part0 : rangeSliceAll 5 21 (mid 4) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line4Part1 : rangeSliceAll 26 44 (mid 4) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line4Part2 : rangeSliceAll 70 101 (mid 4) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line5Part0 : rangeSliceAll 6 21 (mid 5) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line5Part1 : rangeSliceAll 27 46 (mid 5) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line5Part2 : rangeSliceAll 73 98 (mid 5) = true := by decide +kernel

end O3
