import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileTape1touching
import ProfileG2R0N12Data_L3_1
open ScaledGrid
namespace ProfileG2R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row6Part0 : Checked check6 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row6Part48 : Checked check6 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row6Part96 : Checked check6 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row6Part144 : Checked check6 144 185 := segment_sound (size:=41) (by decide +kernel)
theorem row7Part0 : Checked check7 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row7Part48 : Checked check7 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row7Part96 : Checked check7 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row7Part144 : Checked check7 144 185 := segment_sound (size:=41) (by decide +kernel)
end ProfileG2R0N12
