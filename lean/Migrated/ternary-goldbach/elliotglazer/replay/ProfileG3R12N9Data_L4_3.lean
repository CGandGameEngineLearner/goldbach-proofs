import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L3_0
import ProfileG3R12N9Data_L3_1
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row15Part288 : Checked check15 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row15Part384 : Checked check15 384 480 := segment_sound (size:=96) (by decide +kernel)
theorem row15Part480 : Checked check15 480 576 := segment_sound (size:=96) (by decide +kernel)
theorem row15Part576 : Checked check15 576 657 := segment_sound (size:=81) (by decide +kernel)
theorem row16Part0 : Checked check16 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row16Part96 : Checked check16 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row16Part192 : Checked check16 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row16Part288 : Checked check16 288 384 := segment_sound (size:=96) (by decide +kernel)
end ProfileG3R12N9
