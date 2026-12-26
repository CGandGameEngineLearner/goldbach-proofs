import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line18Part0 : rangeSliceAll 19 33 (mid 18) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line18Part1 : rangeSliceAll 52 119 (mid 18) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line19Part0 : rangeSliceAll 20 34 (mid 19) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line19Part1 : rangeSliceAll 54 117 (mid 19) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line20Part0 : rangeSliceAll 21 35 (mid 20) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line20Part1 : rangeSliceAll 56 115 (mid 20) = true := by decide +kernel

end O3
