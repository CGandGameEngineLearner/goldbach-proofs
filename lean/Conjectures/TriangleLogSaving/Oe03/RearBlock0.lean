import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart0 : rangeSliceAll 3 1 rear = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart1 : rangeSliceAll 4 1 rear = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart2 : rangeSliceAll 5 1 rear = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart3 : rangeSliceAll 6 1 rear = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart4 : rangeSliceAll 7 1 rear = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart5 : rangeSliceAll 8 1 rear = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart6 : rangeSliceAll 9 1 rear = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart7 : rangeSliceAll 10 1 rear = true := by decide +kernel

end O3
