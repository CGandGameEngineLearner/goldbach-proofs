import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R22N1Data_L0_0
import ProfileG3R22N1Data_L1_0
open ScaledGrid
namespace ProfileG3R22N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv22 (i : Nat) := witness (w22.fetch i)
end ProfileG3R22N1
