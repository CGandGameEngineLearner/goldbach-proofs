import DirectData
import ScaledLiteral
import FixedTape1positive
import DirectS16R0N4Data_L3_0
open ScaledGrid
namespace DirectS16R0N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked0 : Checked check0 0 237 := segment_sound (size:=237) (by decide +kernel)
theorem checked1 : Checked check1 0 237 := segment_sound (size:=237) (by decide +kernel)
theorem checked2 : Checked check2 0 237 := segment_sound (size:=237) (by decide +kernel)
theorem checked3 : Checked check3 0 237 := segment_sound (size:=237) (by decide +kernel)
end DirectS16R0N4
