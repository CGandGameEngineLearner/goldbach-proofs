import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 64 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel3537 : panel 3537 3713 = true := by decide +kernel

-- This interval has 65 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel3713 : panel 3713 3889 = true := by decide +kernel

-- This interval has 67 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel3889 : panel 3889 4234 = true := by decide +kernel

end Summit.OK4
