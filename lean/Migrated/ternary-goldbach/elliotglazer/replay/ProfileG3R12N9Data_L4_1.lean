import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L3_0
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row13Part96 : Checked check13 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row13Part192 : Checked check13 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row13Part288 : Checked check13 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row13Part384 : Checked check13 384 480 := segment_sound (size:=96) (by decide +kernel)
theorem row13Part480 : Checked check13 480 576 := segment_sound (size:=96) (by decide +kernel)
theorem row13Part576 : Checked check13 576 657 := segment_sound (size:=81) (by decide +kernel)
theorem row14Part0 : Checked check14 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row14Part96 : Checked check14 96 192 := segment_sound (size:=96) (by decide +kernel)
end ProfileG3R12N9
