import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L3_0
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row12Part0 : Checked check12 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row12Part96 : Checked check12 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row12Part192 : Checked check12 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row12Part288 : Checked check12 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row12Part384 : Checked check12 384 480 := segment_sound (size:=96) (by decide +kernel)
theorem row12Part480 : Checked check12 480 576 := segment_sound (size:=96) (by decide +kernel)
theorem row12Part576 : Checked check12 576 657 := segment_sound (size:=81) (by decide +kernel)
theorem row13Part0 : Checked check13 0 96 := segment_sound (size:=96) (by decide +kernel)
end ProfileG3R12N9
