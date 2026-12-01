import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L0_0
import ProfileG3R12N9Data_L1_2
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def wv20 (i : Nat) := witness (w20.fetch i)
end ProfileG3R12N9
