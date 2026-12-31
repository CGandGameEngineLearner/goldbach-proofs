import Conjectures.TriangleLogSaving.Gv01.GXData
namespace GV01
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem xBits_eq : xBits = sift xoff 1999986 := by decide +kernel
end GV01
