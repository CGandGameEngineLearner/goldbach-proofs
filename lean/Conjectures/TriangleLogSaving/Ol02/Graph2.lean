import Conjectures.TriangleLogSaving.Ol02.Directions

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma graph4 : combined pk4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma graph5 : combined pk5 = true := by decide +kernel

end Trip
