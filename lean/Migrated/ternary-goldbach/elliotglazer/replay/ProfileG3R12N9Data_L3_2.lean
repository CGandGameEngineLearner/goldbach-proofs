import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L1_0
import ProfileG3R12N9Data_L1_2
import ProfileG3R12N9Data_L2_1
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check20 := directTest ProfileTape16positive.tape.fetch v20 wv20 etab.fetch atab.fetch 152 40
theorem cap20 : (directNode ProfileTape16positive.tape.fetch v20 wv20 656).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R12N9
