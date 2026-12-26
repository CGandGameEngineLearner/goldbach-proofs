import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line24Part0 : rangeSliceAll 25 42 (mid 24) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line24Part1 : rangeSliceAll 67 104 (mid 24) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line25Part0 : rangeSliceAll 26 44 (mid 25) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line25Part1 : rangeSliceAll 70 101 (mid 25) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line26Part0 : rangeSliceAll 27 46 (mid 26) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line26Part1 : rangeSliceAll 73 98 (mid 26) = true := by decide +kernel

end O3
