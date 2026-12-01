import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L3_0
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row14Part192 : Checked check14 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row14Part288 : Checked check14 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row14Part384 : Checked check14 384 480 := segment_sound (size:=96) (by decide +kernel)
theorem row14Part480 : Checked check14 480 576 := segment_sound (size:=96) (by decide +kernel)
theorem row14Part576 : Checked check14 576 657 := segment_sound (size:=81) (by decide +kernel)
theorem row15Part0 : Checked check15 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row15Part96 : Checked check15 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row15Part192 : Checked check15 192 288 := segment_sound (size:=96) (by decide +kernel)
end ProfileG3R12N9
