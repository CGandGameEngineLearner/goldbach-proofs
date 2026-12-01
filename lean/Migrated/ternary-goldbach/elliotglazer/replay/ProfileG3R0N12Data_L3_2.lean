import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileTape2touching
import ProfileTape8positive
import ProfileG3R0N12Data_L1_0
import ProfileG3R0N12Data_L1_2
import ProfileG3R0N12Data_L1_3
import ProfileG3R0N12Data_L2_1
open ScaledGrid
namespace ProfileG3R0N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check8 := directTest ProfileTape8positive.tape.fetch v8 wv8 etab.fetch atab.fetch 231 49
theorem cap8 : (directNode ProfileTape8positive.tape.fetch v8 wv8 410).b.hi*1000 ≤ 315*scale := by decide +kernel
def check9 := directTest ProfileTape8positive.tape.fetch v9 wv9 etab.fetch atab.fetch 231 49
theorem cap9 : (directNode ProfileTape8positive.tape.fetch v9 wv9 410).b.hi*1000 ≤ 315*scale := by decide +kernel
def check10 := directTest ProfileTape16positive.tape.fetch v10 wv10 etab.fetch atab.fetch 231 49
theorem cap10 : (directNode ProfileTape16positive.tape.fetch v10 wv10 656).b.hi*1000 ≤ 315*scale := by decide +kernel
def check11 := directTest ProfileTape16positive.tape.fetch v11 wv11 etab.fetch atab.fetch 231 49
theorem cap11 : (directNode ProfileTape16positive.tape.fetch v11 wv11 656).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R0N12
