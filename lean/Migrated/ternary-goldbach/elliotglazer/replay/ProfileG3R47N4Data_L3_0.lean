import DirectData
import ScaledLiteral
import ProfileTape1positive
import ProfileG3R47N4Data_L1_0
import ProfileG3R47N4Data_L1_1
import ProfileG3R47N4Data_L2_0
open ScaledGrid
namespace ProfileG3R47N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check47 := directTest ProfileTape1positive.tape.fetch v47 wv47 etab.fetch atab.fetch 58 18
theorem cap47 : (directNode ProfileTape1positive.tape.fetch v47 wv47 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check48 := directTest ProfileTape1positive.tape.fetch v48 wv48 etab.fetch atab.fetch 58 18
theorem cap48 : (directNode ProfileTape1positive.tape.fetch v48 wv48 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check49 := directTest ProfileTape1positive.tape.fetch v49 wv49 etab.fetch atab.fetch 58 18
theorem cap49 : (directNode ProfileTape1positive.tape.fetch v49 wv49 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check50 := directTest ProfileTape1positive.tape.fetch v50 wv50 etab.fetch atab.fetch 58 18
theorem cap50 : (directNode ProfileTape1positive.tape.fetch v50 wv50 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R47N4
