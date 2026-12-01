import DirectData
import ScaledLiteral
import ProfileTape2positive
import ProfileG1R12N1Data_L0_0
import ProfileG1R12N1Data_L1_0
open ScaledGrid
namespace ProfileG1R12N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv12 (i : Nat) := witness (w12.fetch i)
end ProfileG1R12N1
