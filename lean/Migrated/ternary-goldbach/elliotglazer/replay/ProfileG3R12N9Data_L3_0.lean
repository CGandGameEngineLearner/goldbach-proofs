import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L1_0
import ProfileG3R12N9Data_L1_1
import ProfileG3R12N9Data_L2_0
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check12 := directTest ProfileTape16positive.tape.fetch v12 wv12 etab.fetch atab.fetch 152 40
theorem cap12 : (directNode ProfileTape16positive.tape.fetch v12 wv12 656).b.hi*1000 ≤ 315*scale := by decide +kernel
def check13 := directTest ProfileTape16positive.tape.fetch v13 wv13 etab.fetch atab.fetch 152 40
theorem cap13 : (directNode ProfileTape16positive.tape.fetch v13 wv13 656).b.hi*1000 ≤ 315*scale := by decide +kernel
def check14 := directTest ProfileTape16positive.tape.fetch v14 wv14 etab.fetch atab.fetch 152 40
theorem cap14 : (directNode ProfileTape16positive.tape.fetch v14 wv14 656).b.hi*1000 ≤ 315*scale := by decide +kernel
def check15 := directTest ProfileTape16positive.tape.fetch v15 wv15 etab.fetch atab.fetch 152 40
theorem cap15 : (directNode ProfileTape16positive.tape.fetch v15 wv15 656).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R12N9
