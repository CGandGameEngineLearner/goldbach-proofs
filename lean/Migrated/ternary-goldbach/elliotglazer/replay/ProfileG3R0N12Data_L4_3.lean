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

theorem row4Part384 : Checked check4 384 480 := segment_sound (size:=96) (by decide +kernel)
theorem row4Part480 : Checked check4 480 576 := segment_sound (size:=96) (by decide +kernel)
theorem row4Part576 : Checked check4 576 657 := segment_sound (size:=81) (by decide +kernel)
theorem row5Part0 : Checked check5 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row5Part96 : Checked check5 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row5Part192 : Checked check5 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row5Part288 : Checked check5 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row5Part384 : Checked check5 384 411 := segment_sound (size:=27) (by decide +kernel)
end ProfileG3R0N12
