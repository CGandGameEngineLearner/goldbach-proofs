import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 63 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel22548 : panel 22548 22751 = true := by decide +kernel

-- This interval has 67 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel22751 : panel 22751 23253 = true := by decide +kernel

-- This interval has 65 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel23253 : panel 23253 23779 = true := by decide +kernel

end Summit.OK4
