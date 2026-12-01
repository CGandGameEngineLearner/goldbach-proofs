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

theorem row10Part384 : Checked check10 384 480 := segment_sound (size:=96) (by decide +kernel)
theorem row10Part480 : Checked check10 480 576 := segment_sound (size:=96) (by decide +kernel)
theorem row10Part576 : Checked check10 576 657 := segment_sound (size:=81) (by decide +kernel)
theorem row11Part0 : Checked check11 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row11Part96 : Checked check11 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row11Part192 : Checked check11 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row11Part288 : Checked check11 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row11Part384 : Checked check11 384 480 := segment_sound (size:=96) (by decide +kernel)
end ProfileG3R0N12
