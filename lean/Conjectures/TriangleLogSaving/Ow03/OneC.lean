import Conjectures.TriangleLogSaving.Ow03.OneCore

namespace OW03.One

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows73 : chunk 73 91 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows91 : chunk 91 102 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows102 : chunk 102 122 := by decide +kernel

end OW03.One
