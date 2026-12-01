import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape2touching
import ProfileTape8positive
import ProfileG3R0N12Data_L1_0
import ProfileG3R0N12Data_L1_1
import ProfileG3R0N12Data_L2_0
open ScaledGrid
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check0 := directTest ProfileTape2touching.tape.fetch v0 wv0 etab.fetch atab.fetch 231 49
theorem cap0 : (directNode ProfileTape2touching.tape.fetch v0 wv0 215).b.hi*1000 ≤ 315*scale := by decide +kernel
def check1 := directTest ProfileTape8positive.tape.fetch v1 wv1 etab.fetch atab.fetch 231 49
theorem cap1 : (directNode ProfileTape8positive.tape.fetch v1 wv1 410).b.hi*1000 ≤ 315*scale := by decide +kernel
def check2 := directTest ProfileTape8positive.tape.fetch v2 wv2 etab.fetch atab.fetch 231 49
theorem cap2 : (directNode ProfileTape8positive.tape.fetch v2 wv2 410).b.hi*1000 ≤ 315*scale := by decide +kernel
def check3 := directTest ProfileTape8positive.tape.fetch v3 wv3 etab.fetch atab.fetch 231 49
theorem cap3 : (directNode ProfileTape8positive.tape.fetch v3 wv3 410).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R0N12
