import Conjectures.TriangleLogSaving.On04.Check

namespace ON04

set_option maxRecDepth 16384 in
set_option maxHeartbeats 260000000 in
lemma depthTwo (t : Bool) : pairsOK t 2 = true := by cases t <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 260000000 in
lemma depthThree (t : Bool) : pairsOK t 3 = true := by cases t <;> decide +kernel

end ON04
