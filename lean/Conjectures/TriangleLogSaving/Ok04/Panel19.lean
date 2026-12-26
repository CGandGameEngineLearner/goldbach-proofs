import Conjectures.TriangleLogSaving.Ok04.Grid

namespace Summit.OK4

-- This interval has 59 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel30457 : panel 30457 30469 = true := by decide +kernel

-- This interval has 61 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel30469 : panel 30469 30580 = true := by decide +kernel

-- This interval has 62 triples after the intersection tests.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 64000000 in
theorem panel30580 : panel 30580 30603 = true := by decide +kernel

end Summit.OK4
