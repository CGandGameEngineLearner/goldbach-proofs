import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L3_1
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row16Part384 : Checked check16 384 480 := segment_sound (size:=96) (by decide +kernel)
theorem row16Part480 : Checked check16 480 576 := segment_sound (size:=96) (by decide +kernel)
theorem row16Part576 : Checked check16 576 657 := segment_sound (size:=81) (by decide +kernel)
theorem row17Part0 : Checked check17 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row17Part96 : Checked check17 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row17Part192 : Checked check17 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row17Part288 : Checked check17 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row17Part384 : Checked check17 384 480 := segment_sound (size:=96) (by decide +kernel)
end ProfileG3R12N9
