import Conjectures.TriangleLogSaving.Pa03.Prune
namespace PA3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
theorem linked : (allTriples graph) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
theorem only : ((List.range 181).all onlyThree) = true := by decide +kernel
end PA3
