import Conjectures.TriangleLogSaving.Ol02.Outer

namespace Four

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma hasCenters : accounted fans = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma firstChecked : checkFan fan1 = true := by decide +kernel

end Four
