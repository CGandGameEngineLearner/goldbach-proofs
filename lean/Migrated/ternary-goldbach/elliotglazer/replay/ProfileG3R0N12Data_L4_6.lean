import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape2touching
import ProfileTape8positive
import ProfileG3R0N12Data_L3_2
open ScaledGrid
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row9Part96 : Checked check9 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row9Part192 : Checked check9 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row9Part288 : Checked check9 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row9Part384 : Checked check9 384 411 := segment_sound (size:=27) (by decide +kernel)
theorem row10Part0 : Checked check10 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row10Part96 : Checked check10 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row10Part192 : Checked check10 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row10Part288 : Checked check10 288 384 := segment_sound (size:=96) (by decide +kernel)
end ProfileG3R0N12
