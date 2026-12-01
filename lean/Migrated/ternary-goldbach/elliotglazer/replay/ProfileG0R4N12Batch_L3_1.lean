import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R4N12Batch_L1_0
import ProfileG0R4N12Batch_L1_1
import ProfileG0R4N12Batch_L1_2
import ProfileG0R4N12Batch_L2_0
open ScaledGrid
namespace ProfileG0R4N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check8 := directTest ProfileTape1positive.tape.fetch v8 wv8 etab.fetch atab.fetch 160 50
theorem cap8 : (directNode ProfileTape1positive.tape.fetch v8 wv8 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check9 := directTest ProfileTape1positive.tape.fetch v9 wv9 etab.fetch atab.fetch 160 50
theorem cap9 : (directNode ProfileTape1positive.tape.fetch v9 wv9 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check10 := directTest ProfileTape1positive.tape.fetch v10 wv10 etab.fetch atab.fetch 160 50
theorem cap10 : (directNode ProfileTape1positive.tape.fetch v10 wv10 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check11 := directTest ProfileTape1positive.tape.fetch v11 wv11 etab.fetch atab.fetch 160 50
theorem cap11 : (directNode ProfileTape1positive.tape.fetch v11 wv11 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG0R4N12
