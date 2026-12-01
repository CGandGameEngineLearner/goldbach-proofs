import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape1touching
import ProfileG2R0N12Data_L3_2
open ScaledGrid
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row8Part0 : Checked check8 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row8Part48 : Checked check8 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row8Part96 : Checked check8 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row8Part144 : Checked check8 144 185 := segment_sound (size:=41) (by decide +kernel)
theorem row9Part0 : Checked check9 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row9Part48 : Checked check9 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row9Part96 : Checked check9 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row9Part144 : Checked check9 144 185 := segment_sound (size:=41) (by decide +kernel)
end ProfileG2R0N12
