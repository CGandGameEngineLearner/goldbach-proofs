import Conjectures.TriangleLogSaving.Of03.Total
namespace OF03
set_option maxRecDepth 16384 in
set_option maxHeartbeats 240000000 in
lemma summaryPos_ok : summaryFrom (edgeBoth true) = (1188970, 38997, 36375) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 240000000 in
lemma summaryGood_ok : summaryFrom (edgeBoth false) = (1185713, 38861, 36123) := by decide +kernel

end OF03
