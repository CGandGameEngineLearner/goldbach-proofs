import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape1touching
import ProfileG2R0N12Data_L3_0
open ScaledGrid
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row2Part0 : Checked check2 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row2Part48 : Checked check2 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row2Part96 : Checked check2 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row2Part144 : Checked check2 144 185 := segment_sound (size:=41) (by decide +kernel)
theorem row3Part0 : Checked check3 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row3Part48 : Checked check3 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row3Part96 : Checked check3 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row3Part144 : Checked check3 144 185 := segment_sound (size:=41) (by decide +kernel)
end ProfileG2R0N12
