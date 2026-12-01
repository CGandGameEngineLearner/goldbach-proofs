import DirectData
import ScaledLiteral
import ProfileTape16positive
import ProfileG3R12N9Data_L1_0
import ProfileG3R12N9Data_L1_1
import ProfileG3R12N9Data_L1_2
import ProfileG3R12N9Data_L2_0
open ScaledGrid
namespace ProfileG3R12N9
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check16 := directTest ProfileTape16positive.tape.fetch v16 wv16 etab.fetch atab.fetch 152 40
theorem cap16 : (directNode ProfileTape16positive.tape.fetch v16 wv16 656).b.hi*1000 ≤ 315*scale := by decide +kernel
def check17 := directTest ProfileTape16positive.tape.fetch v17 wv17 etab.fetch atab.fetch 152 40
theorem cap17 : (directNode ProfileTape16positive.tape.fetch v17 wv17 656).b.hi*1000 ≤ 315*scale := by decide +kernel
def check18 := directTest ProfileTape16positive.tape.fetch v18 wv18 etab.fetch atab.fetch 152 40
theorem cap18 : (directNode ProfileTape16positive.tape.fetch v18 wv18 656).b.hi*1000 ≤ 315*scale := by decide +kernel
def check19 := directTest ProfileTape16positive.tape.fetch v19 wv19 etab.fetch atab.fetch 152 40
theorem cap19 : (directNode ProfileTape16positive.tape.fetch v19 wv19 656).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG3R12N9
