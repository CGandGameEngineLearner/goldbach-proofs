import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R22N1Data_L1_0
import ProfileG3R22N1Data_L2_0
open ScaledGrid
namespace ProfileG3R22N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check22 := directTest ProfileTape16positive.tape.fetch v22 wv22 etab.fetch atab.fetch 56 8
theorem cap22 : (directNode ProfileTape16positive.tape.fetch v22 wv22 656).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R22N1
