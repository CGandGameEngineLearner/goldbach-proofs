import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R21N1Data_L3_0
open ScaledGrid
namespace ProfileG3R21N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked21 : Checked check21 0 657 := segment_sound (size:=657) (by decide +kernel)
end ProfileG3R21N1
