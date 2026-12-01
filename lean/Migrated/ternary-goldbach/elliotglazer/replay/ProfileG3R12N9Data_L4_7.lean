import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L3_2
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem row20Part0 : Checked check20 0 96 := segment_sound (size:=96) (by decide +kernel)
theorem row20Part96 : Checked check20 96 192 := segment_sound (size:=96) (by decide +kernel)
theorem row20Part192 : Checked check20 192 288 := segment_sound (size:=96) (by decide +kernel)
theorem row20Part288 : Checked check20 288 384 := segment_sound (size:=96) (by decide +kernel)
theorem row20Part384 : Checked check20 384 480 := segment_sound (size:=96) (by decide +kernel)
theorem row20Part480 : Checked check20 480 576 := segment_sound (size:=96) (by decide +kernel)
theorem row20Part576 : Checked check20 576 657 := segment_sound (size:=81) (by decide +kernel)
end ProfileG3R12N9
