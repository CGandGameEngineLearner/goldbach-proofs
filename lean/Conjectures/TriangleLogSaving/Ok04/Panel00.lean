import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 64 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel0 : panel 0 3185 = true := by decide +kernel

-- This interval has 65 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel3185 : panel 3185 3361 = true := by decide +kernel

-- This interval has 64 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel3361 : panel 3361 3537 = true := by decide +kernel

end Summit.OK4
