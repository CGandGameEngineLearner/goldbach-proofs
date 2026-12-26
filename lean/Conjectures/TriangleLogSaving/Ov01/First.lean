import Conjectures.TriangleLogSaving.Ov01.Tally
namespace OV01

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem check0 : audit [0] 0 69 := by decide +kernel

end OV01
