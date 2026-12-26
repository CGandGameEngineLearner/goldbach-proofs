import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 65 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel25829 : panel 25829 26151 = true := by decide +kernel

-- This interval has 68 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel26151 : panel 26151 26489 = true := by decide +kernel

-- This interval has 66 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel26489 : panel 26489 26773 = true := by decide +kernel

end Summit.OK4
