import Conjectures.TriangleLogSaving.Ol02.Directions

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma graph32 : combined pk32 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma graph33 : combined pk33 = true := by decide +kernel

end Trip
