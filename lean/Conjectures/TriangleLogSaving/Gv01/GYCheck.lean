import Conjectures.TriangleLogSaving.Gv01.GYData
namespace GV01
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem yBits_eq : yBits = sift yoff 1999986 := by decide +kernel
end GV01
