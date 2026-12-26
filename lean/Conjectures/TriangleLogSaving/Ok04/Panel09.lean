import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 68 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel23779 : panel 23779 23961 = true := by decide +kernel

-- This interval has 66 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel23961 : panel 23961 24149 = true := by decide +kernel

-- This interval has 64 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel24149 : panel 24149 24325 = true := by decide +kernel

end Summit.OK4
