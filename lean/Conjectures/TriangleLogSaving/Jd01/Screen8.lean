import Conjectures.TriangleLogSaving.Jd01.Prim

namespace JD
set_option maxHeartbeats 45000000 in
set_option maxRecDepth 8192 in
theorem screen8 : screen 8 = true := by decide +kernel
end JD
