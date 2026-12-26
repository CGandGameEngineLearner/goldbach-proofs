import Conjectures.TriangleLogSaving.Pa03.Prune
namespace PA3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
theorem fc : ((triples 183).all (supports 183)) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
theorem lastPair : ((triples 183).all excludeLast) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
theorem lastFlip : ((List.range 181).all lastCheck) = true := by decide +kernel
end PA3
