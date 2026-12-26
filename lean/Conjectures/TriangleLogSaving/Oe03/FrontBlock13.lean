import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line33Part0 : rangeSliceAll 34 70 (mid 33) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line33Part1 : rangeSliceAll 104 67 (mid 33) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line34Part0 : rangeSliceAll 35 76 (mid 34) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line34Part1 : rangeSliceAll 111 60 (mid 34) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line35Part0 : rangeSliceAll 36 83 (mid 35) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line35Part1 : rangeSliceAll 119 52 (mid 35) = true := by decide +kernel

end O3
