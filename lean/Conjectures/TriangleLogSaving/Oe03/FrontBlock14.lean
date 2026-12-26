import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line36Part0 : rangeSliceAll 37 93 (mid 36) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line36Part1 : rangeSliceAll 130 41 (mid 36) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line37Part0 : rangeSliceAll 38 108 (mid 37) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line37Part1 : rangeSliceAll 146 25 (mid 37) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart0 : rangeSliceAll 38 1 front = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem linesPart1 : rangeSliceAll 39 1 front = true := by decide +kernel

end O3
