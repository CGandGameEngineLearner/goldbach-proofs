import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line21Part0 : rangeSliceAll 22 37 (mid 21) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line21Part1 : rangeSliceAll 59 112 (mid 21) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line22Part0 : rangeSliceAll 23 38 (mid 22) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line22Part1 : rangeSliceAll 61 110 (mid 22) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line23Part0 : rangeSliceAll 24 40 (mid 23) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line23Part1 : rangeSliceAll 64 107 (mid 23) = true := by decide +kernel

end O3
