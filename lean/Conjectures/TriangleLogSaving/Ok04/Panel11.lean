import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 64 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel25086 : panel 25086 25366 = true := by decide +kernel

-- This interval has 68 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel25366 : panel 25366 25637 = true := by decide +kernel

-- This interval has 65 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel25637 : panel 25637 25829 = true := by decide +kernel

end Summit.OK4
