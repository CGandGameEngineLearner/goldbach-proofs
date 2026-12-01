import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape2touching
import ProfileTape8positive
import ProfileG3R0N12Data_L3_0
import ProfileG3R0N12Data_L3_1
open ScaledGrid
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row3Part96 : Checked check3 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row3Part192 : Checked check3 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row3Part288 : Checked check3 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row3Part384 : Checked check3 384 411 := segment_sound (size:=27) (by decide +kernel)
theorem row4Part0 : Checked check4 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row4Part96 : Checked check4 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row4Part192 : Checked check4 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row4Part288 : Checked check4 288 384 := segment_sound (size:=96) (by decide +kernel)
end ProfileG3R0N12
