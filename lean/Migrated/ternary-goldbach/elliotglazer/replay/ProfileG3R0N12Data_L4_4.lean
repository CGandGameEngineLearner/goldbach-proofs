import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape2touching
import ProfileTape8positive
import ProfileG3R0N12Data_L3_1
open ScaledGrid
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row6Part0 : Checked check6 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row6Part96 : Checked check6 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row6Part192 : Checked check6 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row6Part288 : Checked check6 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row6Part384 : Checked check6 384 411 := segment_sound (size:=27) (by decide +kernel)
theorem row7Part0 : Checked check7 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row7Part96 : Checked check7 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row7Part192 : Checked check7 192 288 := segment_sound (size:=96) (by decide +kernel)
end ProfileG3R0N12
