import DirectData
import ScaledLiteral
import ProfileTape2positive
import ProfileG1R12N1Data_L3_0
open ScaledGrid
namespace ProfileG1R12N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row12Part0 : Checked check12 0 48 := segment_sound (size:=48) (by decide +kernel)
theorem row12Part48 : Checked check12 48 96 := segment_sound (size:=48) (by decide +kernel)
theorem row12Part96 : Checked check12 96 144 := segment_sound (size:=48) (by decide +kernel)
theorem row12Part144 : Checked check12 144 192 := segment_sound (size:=48) (by decide +kernel)
theorem row12Part192 : Checked check12 192 225 := segment_sound (size:=33) (by decide +kernel)
end ProfileG1R12N1
