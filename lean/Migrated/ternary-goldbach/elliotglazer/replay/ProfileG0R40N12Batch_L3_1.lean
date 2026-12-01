import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R40N12Batch_L1_0
import ProfileG0R40N12Batch_L1_1
import ProfileG0R40N12Batch_L1_2
import ProfileG0R40N12Batch_L2_0
open ScaledGrid
namespace ProfileG0R40N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def check44 := directTest ProfileTape1positive.tape.fetch v44 wv44 etab.fetch atab.fetch 160 50
theorem cap44 : (directNode ProfileTape1positive.tape.fetch v44 wv44 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check45 := directTest ProfileTape1positive.tape.fetch v45 wv45 etab.fetch atab.fetch 160 50
theorem cap45 : (directNode ProfileTape1positive.tape.fetch v45 wv45 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check46 := directTest ProfileTape1positive.tape.fetch v46 wv46 etab.fetch atab.fetch 160 50
theorem cap46 : (directNode ProfileTape1positive.tape.fetch v46 wv46 184).b.hi*1000 ≤ 315*scale := by decide +kernel
def check47 := directTest ProfileTape1positive.tape.fetch v47 wv47 etab.fetch atab.fetch 160 50
theorem cap47 : (directNode ProfileTape1positive.tape.fetch v47 wv47 184).b.hi*1000 ≤ 315*scale := by decide +kernel
end ProfileG0R40N12
