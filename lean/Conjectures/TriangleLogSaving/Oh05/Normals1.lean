import Mathlib
import Conjectures.TriangleLogSaving.Oh05.Frames

namespace Summit.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked210 : Cover.check eval 210 210 = true := by decide +kernel

end Summit.Gale
