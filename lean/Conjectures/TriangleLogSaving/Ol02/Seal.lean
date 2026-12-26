import Conjectures.TriangleLogSaving.Ol02.Directions

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma verifiedA : verifiedBatch seedsA = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma verifiedB : verifiedBatch seedsB = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma verifiedC : verifiedBatch seedsC = true := by decide +kernel

end Trip
