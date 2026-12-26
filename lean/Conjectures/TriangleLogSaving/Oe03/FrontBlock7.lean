import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line15Part0 : rangeSliceAll 16 29 (mid 15) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line15Part1 : rangeSliceAll 45 126 (mid 15) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line16Part0 : rangeSliceAll 17 30 (mid 16) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line16Part1 : rangeSliceAll 47 124 (mid 16) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line17Part0 : rangeSliceAll 18 32 (mid 17) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line17Part1 : rangeSliceAll 50 121 (mid 17) = true := by decide +kernel

end O3
