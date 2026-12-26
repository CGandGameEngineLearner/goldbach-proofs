import Conjectures.TriangleLogSaving.Pa03.Prune
namespace PA3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 250000000 in
theorem fb : ((triples 182).all (supports 182)) = true := by decide +kernel
end PA3
