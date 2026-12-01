import DirectData
import ScaledLiteral
import FixedTape1positive
import DirectS16R0N4Data_L1_0
import DirectS16R0N4Data_L1_1
import DirectS16R0N4Data_L2_0
open ScaledGrid
namespace DirectS16R0N4
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check0 := directTest FixedTape1positive.tape.fetch v0 wv0 etab.fetch atab.fetch 111 24
theorem cap0 : (directNode FixedTape1positive.tape.fetch v0 wv0 236).b.hi*1000 ≤ 315*scale := by decide +kernel
def check1 := directTest FixedTape1positive.tape.fetch v1 wv1 etab.fetch atab.fetch 111 24
theorem cap1 : (directNode FixedTape1positive.tape.fetch v1 wv1 236).b.hi*1000 ≤ 315*scale := by decide +kernel
def check2 := directTest FixedTape1positive.tape.fetch v2 wv2 etab.fetch atab.fetch 111 24
theorem cap2 : (directNode FixedTape1positive.tape.fetch v2 wv2 236).b.hi*1000 ≤ 315*scale := by decide +kernel
def check3 := directTest FixedTape1positive.tape.fetch v3 wv3 etab.fetch atab.fetch 111 24
theorem cap3 : (directNode FixedTape1positive.tape.fetch v3 wv3 236).b.hi*1000 ≤ 315*scale := by decide +kernel
end DirectS16R0N4
