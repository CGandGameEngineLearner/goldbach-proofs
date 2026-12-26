import Conjectures.TriangleLogSaving.Ow03.OneCore

namespace OW03.One

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows29 : chunk 29 52 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows52 : chunk 52 65 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows65 : chunk 65 73 := by decide +kernel

end OW03.One
