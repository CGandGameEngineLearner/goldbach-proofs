import DirectData
import ScaledLiteral
import ProfileTape2positive
import ProfileG1R12N1Data_L3_0
import ProfileG1R12N1Data_L4_0
open ScaledGrid
namespace ProfileG1R12N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked12 : Checked check12 0 225 := (Checked.join (Checked.join row12Part0 row12Part48) (Checked.join row12Part96 (Checked.join row12Part144 row12Part192)))
end ProfileG1R12N1
