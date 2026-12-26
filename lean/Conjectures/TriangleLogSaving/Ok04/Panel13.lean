import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 68 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel26773 : panel 26773 27051 = true := by decide +kernel

-- This interval has 67 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel27051 : panel 27051 27295 = true := by decide +kernel

-- This interval has 68 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel27295 : panel 27295 27494 = true := by decide +kernel

end Summit.OK4
