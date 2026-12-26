import Conjectures.TriangleLogSaving.Ow03.OneCore

namespace OW03.One

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows4 : chunk 4 11 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows11 : chunk 11 18 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows18 : chunk 18 29 := by decide +kernel

end OW03.One
