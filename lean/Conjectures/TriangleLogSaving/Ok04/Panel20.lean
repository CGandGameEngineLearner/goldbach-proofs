import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 66 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel30603 : panel 30603 30809 = true := by decide +kernel

-- This interval has 53 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel30809 : panel 30809 30976 = true := by decide +kernel

end Summit.OK4
