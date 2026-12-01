import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape1touching
import ProfileG2R0N12Data_L3_1
open ScaledGrid
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row4Part0 : Checked check4 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row4Part48 : Checked check4 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row4Part96 : Checked check4 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row4Part144 : Checked check4 144 185 := segment_sound (size:=41) (by decide +kernel)
theorem row5Part0 : Checked check5 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row5Part48 : Checked check5 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row5Part96 : Checked check5 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row5Part144 : Checked check5 144 185 := segment_sound (size:=41) (by decide +kernel)
end ProfileG2R0N12
