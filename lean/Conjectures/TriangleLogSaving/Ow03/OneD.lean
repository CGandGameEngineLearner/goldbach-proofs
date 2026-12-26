import Conjectures.TriangleLogSaving.Ow03.OneCore

namespace OW03.One

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows122 : chunk 122 128 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows128 : chunk 128 146 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 45000000 in
theorem rows146 : chunk 146 181 := by decide +kernel

end OW03.One
