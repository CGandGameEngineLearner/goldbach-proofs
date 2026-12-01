import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R21N1Data_L1_0
import ProfileG3R21N1Data_L2_0
open ScaledGrid
namespace ProfileG3R21N1
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check21 := directTest ProfileTape16positive.tape.fetch v21 wv21 etab.fetch atab.fetch 56 8
theorem cap21 : (directNode ProfileTape16positive.tape.fetch v21 wv21 656).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R21N1
