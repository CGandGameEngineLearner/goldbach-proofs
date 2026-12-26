import Conjectures.TriangleLogSaving.Pa03.Packed
namespace PA3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 180000000 in
theorem screen181 : allTriples (screen 181) = true := by decide +kernel
end PA3
