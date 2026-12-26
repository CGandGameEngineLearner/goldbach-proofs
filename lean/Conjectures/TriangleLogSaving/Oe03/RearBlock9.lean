import Conjectures.TriangleLogSaving.Oe03.Lookup

namespace O3
open JG13KPrime
set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart72 : rangeSliceAll 129 29 rear = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 1000000000 in
theorem rear_okPart73 : rangeSliceAll 158 15 rear = true := by decide +kernel

end O3
