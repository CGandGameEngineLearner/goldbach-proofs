import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R4N12Batch_L1_0
import ProfileG0R4N12Batch_L1_1
import ProfileG0R4N12Batch_L2_0
open ScaledGrid
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check4 := directTest ProfileTape1positive.tape.fetch v4 wv4 etab.fetch atab.fetch 160 50
theorem cap4 : (directNode ProfileTape1positive.tape.fetch v4 wv4 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check5 := directTest ProfileTape1positive.tape.fetch v5 wv5 etab.fetch atab.fetch 160 50
theorem cap5 : (directNode ProfileTape1positive.tape.fetch v5 wv5 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check6 := directTest ProfileTape1positive.tape.fetch v6 wv6 etab.fetch atab.fetch 160 50
theorem cap6 : (directNode ProfileTape1positive.tape.fetch v6 wv6 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check7 := directTest ProfileTape1positive.tape.fetch v7 wv7 etab.fetch atab.fetch 160 50
theorem cap7 : (directNode ProfileTape1positive.tape.fetch v7 wv7 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG0R4N12
