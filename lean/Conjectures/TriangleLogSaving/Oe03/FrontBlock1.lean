import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line2Part0 : rangeSliceAll 3 20 (mid 2) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line2Part1 : rangeSliceAll 23 38 (mid 2) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line2Part2 : rangeSliceAll 61 110 (mid 2) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line3Part0 : rangeSliceAll 4 20 (mid 3) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line3Part1 : rangeSliceAll 24 40 (mid 3) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line3Part2 : rangeSliceAll 64 107 (mid 3) = true := by decide +kernel

end O3
