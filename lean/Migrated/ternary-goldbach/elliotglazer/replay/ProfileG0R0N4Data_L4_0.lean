import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape1touching
import ProfileG0R0N4Data_L3_0
open ScaledGrid
namespace ProfileG0R0N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked0 : Checked check0 0 179 := segment_sound (size:=179) (by decide +kernel)
theorem checked1 : Checked check1 0 185 := segment_sound (size:=185) (by decide +kernel)
theorem checked2 : Checked check2 0 185 := segment_sound (size:=185) (by decide +kernel)
theorem checked3 : Checked check3 0 185 := segment_sound (size:=185) (by decide +kernel)
end ProfileG0R0N4
