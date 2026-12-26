import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 68 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel10442 : panel 10442 12873 = true := by decide +kernel

-- This interval has 67 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel12873 : panel 12873 15154 = true := by decide +kernel

-- This interval has 68 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel15154 : panel 15154 17168 = true := by decide +kernel

end Summit.OK4
