import Conjectures.TriangleLogSaving.Ol02.Directions

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma graph2 : combined pk2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma graph3 : combined pk3 = true := by decide +kernel

end Trip
