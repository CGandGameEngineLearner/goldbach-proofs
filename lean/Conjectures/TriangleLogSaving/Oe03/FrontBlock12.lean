import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line30Part0 : rangeSliceAll 31 57 (mid 30) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line30Part1 : rangeSliceAll 88 83 (mid 30) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line31Part0 : rangeSliceAll 32 61 (mid 31) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line31Part1 : rangeSliceAll 93 78 (mid 31) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line32Part0 : rangeSliceAll 33 65 (mid 32) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line32Part1 : rangeSliceAll 98 73 (mid 32) = true := by decide +kernel

end O3
