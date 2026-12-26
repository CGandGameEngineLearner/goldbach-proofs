import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 64 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel4234 : panel 4234 4410 = true := by decide +kernel

-- This interval has 67 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel4410 : panel 4410 4952 = true := by decide +kernel

-- This interval has 67 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel4952 : panel 4952 6194 = true := by decide +kernel

end Summit.OK4
