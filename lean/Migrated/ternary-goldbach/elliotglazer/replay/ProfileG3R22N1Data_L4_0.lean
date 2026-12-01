import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R22N1Data_L3_0
open ScaledGrid
namespace ProfileG3R22N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row22Part0 : Checked check22 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row22Part96 : Checked check22 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row22Part192 : Checked check22 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row22Part288 : Checked check22 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row22Part384 : Checked check22 384 480 := segment_sound (size:=96) (by decide +kernel)
theorem row22Part480 : Checked check22 480 576 := segment_sound (size:=96) (by decide +kernel)
theorem row22Part576 : Checked check22 576 657 := segment_sound (size:=81) (by decide +kernel)
end ProfileG3R22N1
