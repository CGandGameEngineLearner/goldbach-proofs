import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line12Part0 : rangeSliceAll 13 27 (mid 12) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line12Part1 : rangeSliceAll 40 131 (mid 12) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line13Part0 : rangeSliceAll 14 27 (mid 13) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line13Part1 : rangeSliceAll 41 130 (mid 13) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line14Part0 : rangeSliceAll 15 28 (mid 14) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line14Part1 : rangeSliceAll 43 128 (mid 14) = true := by decide +kernel

end O3
