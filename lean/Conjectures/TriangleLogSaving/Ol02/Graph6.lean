import Conjectures.TriangleLogSaving.Ol02.Directions

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma graph12 : combined pk12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma graph13 : combined pk13 = true := by decide +kernel

end Trip
