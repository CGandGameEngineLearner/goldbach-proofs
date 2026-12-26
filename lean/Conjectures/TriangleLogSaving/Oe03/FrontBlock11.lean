import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line27Part0 : rangeSliceAll 28 48 (mid 27) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line27Part1 : rangeSliceAll 76 95 (mid 27) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line28Part0 : rangeSliceAll 29 51 (mid 28) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line28Part1 : rangeSliceAll 80 91 (mid 28) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line29Part0 : rangeSliceAll 30 54 (mid 29) = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem line29Part1 : rangeSliceAll 84 87 (mid 29) = true := by decide +kernel

end O3
